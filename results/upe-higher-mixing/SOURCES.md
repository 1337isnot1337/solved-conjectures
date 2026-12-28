# The problem and related work

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3530)

## The problem

S. Zhang and X. Zhou, [Uniformly positive entropy and mixing in minimal systems](https://arxiv.org/abs/2611.24665), November 2026, Problem 7.4. Let $`(X,T)`$ be a minimal system with UPE of order two. For every choice of nonempty open sets $`U_0,U_1,U_2\subset X`$, does there exist $`N\ge1`$ such that

```math
U_0\cap T^{-a}U_1\cap T^{-(a+b)}U_2\neq\emptyset\qquad(a,b\ge N)?
```

They write that to the best of their knowledge the problem remains open.

## Related work

* Theorem 1.1 of the same paper says that a minimal system with UPE of order two is topologically mixing. This is the statement for two sets.
* F. M. Dekking and M. Keane constructed a minimal substitution system that is mixing and not mixing of order three. Zhang and Zhou point out that it has zero entropy, so it does not answer the problem.
* D. Kerr and H. Li, [Independence in topological and C*-dynamics](https://arxiv.org/abs/math/0603585), Theorem 3.16, identify entropy tuples with independence tuples. The proof uses this theorem.
* W. Huang and X. Ye, A local variational relation and applications, Israel Journal of Mathematics 151 (2006), showed for general systems that UPE of order $`k`$ does not imply UPE of order $`k+1`$. The example here is minimal.
* A second result in this collection, on [independent pairs in minimal systems](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/independent-pairs-minimal/README.md), concerns a question of García-Ramos and Li and uses a different construction.

## Search for an earlier resolution

On 27 December 2026 (UTC) I searched arXiv, DataCite with Zenodo, GitHub issues including https://github.com/lefttosolve2/open-math-agents, the shared snapshots of public collections used in this project with https://github.com/wispiANt/lean-proofs, and the open web with extended searches. Semantic Scholar listed no papers that cite the source paper. OpenAlex refused the query because of a rate limit. I found no answer. Unindexed, unpublished or very recent work could have been missed.
