# Review and sources for the order of Pach's selection constant

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3305)

## Exact target

J. Pach, [*A Tverberg-type result on multicolored simplices*](https://doi.org/10.1016/S0925-7721(97)00022-9), Comput. Geom. 10 (1998), 71–76, proved the selection theorem. R. Karasev, J. Kynčl, P. Paták, Z. Patáková and M. Tancer, [*Bounds for Pach's selection theorem and for the minimum solid angle in a simplex*](https://arxiv.org/pdf/1403.8147#page=2), Discrete Comput. Geom. 54 (2015), define $`c_d^{\sup}`$ as the largest constant for which the theorem holds and set out to estimate it. They write:

> The goal of this paper is to establish tighter bounds on $`c_d^{\sup}`$.

- **Upper estimate.** Theorem 2 of that paper gives $`c_d^{\sup}\le e^{-(1/2-o(1))d\ln d}`$.
- **Lower estimate.** Theorem 1.6 of J. Fox, J. Pach and A. Suk, [*A polynomial regularity lemma for semialgebraic hypergraphs and its applications in geometry and property testing*](https://arxiv.org/pdf/1502.01730#page=5), SIAM J. Comput. 45 (2016), gives $`c_d^{\sup}\ge2^{-O(d^2\log(d+1))}`$.

Fox, Pach and Suk [compare](https://arxiv.org/pdf/1502.01730#page=3) the same two orders for their density theorem on semialgebraic hypergraphs and note that “there is still a gap between the lower and upper bounds”.

**Scope.** The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-selection-constant/PROOF.md) determines the order of $`\ln(1/c_d^{\sup})`$, which is $`d\ln d`$. The upper estimate for $`c_d^{\sup}`$ is the theorem of Karasev and coauthors. The new part is the lower estimate. The limit of $`\ln(1/c_d^{\sup})/(d\ln d)`$ is not determined. If it exists, it lies in $`[\frac12,2]`$. No numbered conjecture in these papers states this order, so the target is the gap between the two published estimates. The general density theorem for semialgebraic hypergraphs is not improved.

## Proof review

Claude wrote the proof. Three AI sessions that did not take part in the work read it, two of OpenAI Codex and one of Claude. All three read the full text at Git blob `90955b57b71d178eddb3df1e7cc5fb47856e74ae` and found no gap. They checked these points.

- The induction in Lemma 3, including the case of two variables, the averages over circles and the limit $`t\to1`$.
- The constant in Corollary 4.
- The reduction to general position and the passage between cones and simplices.
- The use of the theorems of Forster and Gurvits, with the normalization of the matrices $`A_i`$.
- The choice of the stable level in Section 3 and its constants.
- The count of cells when the points of one colour span a proper subspace.
- Claims 5 and 6 and the diagonal dominance in Section 5.

They then read the changes up to blob `c12c93027de6c0f2af223e35f30431ef21a2aead` at [research commit 83010d3a](https://github.com/1337isnot1337/solved-conjectures/blob/83010d3ac8c49eb9ff554da3d551548e805db3c9/research/pach-selection-constant/PROOF.md). These are two clarifications in Sections 1 and 4 and new versions of Remarks 1 and 3. All three passed them. Both Codex sessions asked for a correct description of the arc weights in Remark 3, and the Claude session asked for sets of distinct points in Remark 1. The published text contains both corrections, links to the sources and no other mathematical change.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later, and it does not assume the cited theorems. The readers did not verify the proofs of the theorems it cites. Theorem 1 uses the theorems of Forster and Gurvits. Corollary 2 also uses the upper estimate of Karasev and coauthors.

## Computation

The proof does not depend on computation.

## Related work

- Brown, Laddha, Pittu, Singh and Tetali, [*Determinant maximization via matroid intersection algorithms*](https://arxiv.org/abs/2207.04318), FOCS 2022, use exchange cycles for a different purpose. Remark 3 explains that their Lemma 7 can replace Lemma 3 with a weaker constant. We do not know of an earlier use for Pach's theorem.
- The bound for the structured singular value in Remark 2 is due to Megretski.
- Bukh and Hubard, [*On a topological version of Pach's overlap theorem*](https://arxiv.org/abs/1708.04350), and Bárány, Meshulam, Nevo and Tancer, [*Pach's selection theorem does not admit a topological extension*](https://arxiv.org/abs/1610.05053), study other versions of the theorem. They do not improve the estimates for $`c_d^{\sup}`$.
- Recent bounds for the [same-type lemma](https://arxiv.org/abs/2309.10731) have constants that are too small to give this result.

## Search for earlier resolutions

No improvement of the lower estimate from 2016 was found on 27 December 2026. The search covered these sources.

- Papers that cite Pach's paper (32 in OpenCitations), the paper of Karasev and coauthors (9 in Semantic Scholar) and the paper of Fox, Pach and Suk (63 in Semantic Scholar).
- arXiv queries on the selection theorem, positive fractions and rainbow simplices. A [preprint of December 2026](https://arxiv.org/abs/2612.38618) on the second selection lemma cites the estimates of 2015 and 2016 as the current ones.
- DataCite (which includes Zenodo, figshare and Valency Hub) and general web search.
- hexagonmath.org, the Palomar registry, OpenAI's manuscript index, the Omega tracker, open-math-agents, formal-conjectures and Kiwi.
- Both branches and the issues of this repository.

**Limits.** GitHub code search and OpenAlex refused requests because of rate limits. A bounded search cannot prove that no other solution exists.
