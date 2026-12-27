# Review and sources for interleaving points on convex curves

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3267)

## Exact target

N. Alon, H. Kaplan, G. Nivasch, M. Sharir and S. Smorodinsky, [*Weak ε-nets and interval chains*](https://doi.org/10.1145/1455248.1455252), J. ACM 55 (2008), Article 28, with an [author copy](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf). [Section 5](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf#page=27) says:

> Another open issue is to determine how tight the bounds are for the case of point sets along the moment curve $`\mu_d`$. For example, does $`j`$ really have to be quadratic in $`d`$ in Lemma 2.2?

[Lemma 2.2](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf#page=8) has $`j=(d^2+d+2)/2`$ for even $`d`$ and $`j=(d^2+1)/2`$ for odd $`d`$. Theorems 1 and 2 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/PROOF.md) show that the right order is linear in $`d`$, which answers the question in the negative. The best constant is not determined. The first sentence of the quotation, on the size of weak nets, is answered only for the order of the degree in $`\alpha(r)`$.

Corollary 5 answers Question 3 of E. Roldán-Pensado, [*Alternating Tverberg partitions with tolerance*](https://arxiv.org/abs/2612.40327), positively. It does not find the exact value of $`c_0(d,r)`$, which is Problem 3.3 of [García-Colín, Raggi and Roldán-Pensado](https://arxiv.org/abs/1606.01559).

## Proof review

Claude wrote the proof. Three AI sessions that did not take part in the work read it, two of OpenAI Codex and one of Claude. All three read Git blob `df1fd7da87e4ea7abc9aef350b91f0217d5f55b0` and found no gap in Sections 1 to 3 or in Corollary 5. They checked these points.

- Both cases of Step 1 of the Lemma, the disjointness of the events $`A_j`$, the sign argument in Step 2 and the integral.
- The separation of the product of the hulls from the diagonal, and the count of sign changes in different blocks.
- The passage from finitely many sets to all of them by compactness, and the limit that puts $`x`$ in $`\mathop{\mathrm{conv}}A`$.
- The three polynomials of Theorem 2 and the intervals at the ends.
- The statements quoted from the sources.

Both Codex sessions found that the first version of Corollary 4 ignored rounding in the block sizes. The proof now uses twice as many blocks and is written out in full. They read the revised text at [research commit 2f0cc90a](https://github.com/1337isnot1337/solved-conjectures/blob/2f0cc90a73bd98fee36342e29ac54209124da492/research/interleaving-convex-curves/PROOF.md), Git blob `a78ad8f3bd2e66754efe3426dc503ffc40934b9c`, and passed every change. The published text differs from it only in the punctuation and italics of one sentence in the introduction, changed so that GitHub shows its formulas.

This is an internal mathematical review by AI systems. The proof has not been refereed or formalized. The readers did not verify the proofs of the cited theorems. Corollary 4 uses Theorem 1.5 of the 2008 paper. Theorems 1 to 3 and Corollary 5 use only elementary facts.

## Computation

The proof does not depend on computation. One short simulation of the random sign changes in the Lemma gave no frequency below 0.27, well above the proved bound 0.0798.

## Earlier work

- Alon and coauthors prove Lemma 2.2 with Tverberg's theorem and give a second proof with centerpoints. A remark after their Lemma 2.3 extends the method to curves that meet every hyperplane in at most $`q`$ points.
- Bukh, Matoušek and Nivasch, [*Lower bounds for weak epsilon-nets and stair-convexity*](https://arxiv.org/abs/0812.5039), prove the lower bound for weak nets quoted after Corollary 4.
- Roldán-Pensado uses the function $`\mathop{\mathrm{Re}}(-u+\sqrt{-1})^d`$ and its rotated copies for three alternating sets. Theorem 2 uses the same construction.

## Search for earlier resolutions

No earlier answer to either question was found on 27 December 2026. The search covered these sources.

- The 33 papers that Semantic Scholar lists as citing the 2008 paper, and the 13 listed by OpenCitations.
- arXiv listings on Tverberg partitions and weak nets through 21 December 2026, including recent preprints on [tolerance](https://arxiv.org/abs/2612.30206), [discrepancy](https://arxiv.org/abs/2609.24775) and [weak nets](https://arxiv.org/abs/2610.40982).
- DataCite (which includes Zenodo and figshare) and general web search.
- GitHub code, repositories and issues, the Omega tracker, Principia Math, open-math-agents, formal-conjectures and Kiwi.
- AFTD, which lists the question about $`c_0(d,r)`$ as open under OP-4490.
- Both branches and the issues of this repository.

**Limits.** OpenAlex refused requests because of a rate limit. A bounded search cannot prove that no other solution exists.
