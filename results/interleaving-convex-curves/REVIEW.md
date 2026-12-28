# Review and sources for interleaving points on convex curves

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3267)

## Exact target

N. Alon, H. Kaplan, G. Nivasch, M. Sharir and S. Smorodinsky, [*Weak ε-nets and interval chains*](https://doi.org/10.1145/1455248.1455252), J. ACM 55 (2008), Article 28, with an [author copy](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf). [Section 5](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf#page=27) says:

> Another open issue is to determine how tight the bounds are for the case of point sets along the moment curve $`\mu_d`$. For example, does $`j`$ really have to be quadratic in $`d`$ in Lemma 2.2?

[Lemma 2.2](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf#page=8) has $`j=(d^2+d+2)/2`$ for even $`d`$ and $`j=(d^2+1)/2`$ for odd $`d`$. Theorems 1 and 2 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/PROOF.md) show that the right order is linear in $`d`$, which answers the question in the negative. The best constant is not determined. The first sentence of the quotation, on the size of weak nets, is answered only for the order of the degree in $`\alpha(r)`$.

Corollary 5 answers Question 3 of E. Roldán-Pensado, [*Alternating Tverberg partitions with tolerance*](https://arxiv.org/abs/2612.40327), positively. It does not find the exact value of $`c_0(d,r)`$, which is Problem 3.3 of [García-Colín, Raggi and Roldán-Pensado](https://arxiv.org/abs/1606.01559).

Both answers follow from an [earlier text](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/REVIEW.md#earlier-answer).

## Earlier answer

**Corrected on 27 December 2026.** The first version of this page said that we had found no earlier answer to either question. Our search had missed one, and our result is not the first.

**The earlier text.** The repository [xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo) of Infinilux contains *A universal linear bound for alternating Tverberg partitions*. These are the times of the pushes to its public main branch, in UTC.

| Time | Content |
| --- | --- |
| 26 December 2026, 20:19:32 | [First version](https://github.com/Infinilux/xiaoti-kuangzuo/blob/254d3696dbd8b97a4caaf311e5c5c1a428abce83/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md): $`c_0(d,r)\le257dr`$ |
| 26 December 2026, 20:21:35 | [Second version](https://github.com/Infinilux/xiaoti-kuangzuo/blob/713210879cbc65c9f8e9246b5df271d1c795556a/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md): $`c_0(d,r)\le128dr`$ |
| 26 December 2026, 23:27:38 | [Version with constant 24](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md): $`c_0(d,r)\le24dr`$ and a theorem on blocks |
| 27 December 2026, 01:58:30 | [Lean proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/91cba26b4065aa9e30a14266a05f8ec37e453b7a/adjacent-math/alternating-tverberg/lean/Tverberg32.lean) of the theorem on blocks with the constant 32 |

Our [issue](https://github.com/1337isnot1337/solved-conjectures/issues/3267) is from 27 December 2026, 10:26:52, and our first proof followed at 10:33:47.

**Roldán-Pensado’s Question 3.** The first version answers it. Our Corollary 5 only has a smaller constant.

**The question of Alon and coauthors.** The earlier text does not mention it. We derive the answer from the theorem on blocks in the version with constant 24. That theorem says the following. Color an order-type homogeneous sequence in $`\mathbb R^d`$ with $`r`$ colors. Suppose that it has $`24d`$ disjoint blocks, one after the other, and that each block contains every color, in any order. Then the convex hulls of the color classes have a common point.

1. Let $`A`$ be a set of $`24d+1`$ points on a convex curve. Any $`d+1`$ points of the curve are affinely independent, and their orientation is continuous on the connected set of ordered $`(d+1)`$-tuples. So distinct points in order along the curve are order-type homogeneous.
2. Let $`B_1,\dots,B_r`$ be sets with exactly one point in each of the $`24d`$ open arcs between neighboring points of $`A`$. Give the points of $`B_i`$ the color $`i`$. If all these points are distinct, then every arc is a block with all colors. So the hulls of the $`B_i`$ have a common point.
3. Now some points may coincide. If the compact hulls had no common point, the same would hold after a small move of the points inside their arcs that makes them distinct. This contradicts step 2.
4. By compactness, one point $`x`$ lies in the hulls of all such sets, and so in the hull of every set interleaving with $`A`$. It also lies in $`\mathop{\mathrm{conv}}A`$, because the points can tend to the left ends of the arcs.

So $`j=24d+1`$ is enough in Lemma 2.2 of Alon and coauthors. The two versions before it do not give this directly, because they need the same order of colors in all blocks.

**What we checked.** The Claude session that wrote our proof read the first version and the version with constant 24 completely and found no gap. We did not run the Lean files.

**Comparison.** Both proofs separate the hulls by affine functions with sum 0, combine these with independent Cauchy coefficients, and bound from below the probability of a sign change in each block. We did not know the earlier text when we published ours. These points are not in it.

- The constant 13 in place of 24, from a sharper estimate in the Lemma.
- Theorem 2: on the moment curve $`\lfloor3d/2\rfloor-1`$ points are not enough.
- The statement for all sequences in which affine functions change sign at most $`q`$ times.
- The answer to the question of Alon and coauthors in words, and Corollary 4 on weak nets. With the constant 24 in place of 13, the same argument gives a degree linear in $`d`$ too.

**Refinement.** A separate [research note](https://github.com/1337isnot1337/solved-conjectures/blob/fc88389230355e7add5df76360a1fa680a979324/research/interleaving-convex-curves/SIX.md) by OpenAI Codex and Cinna Davis, written later, lowers the constant from 13 to 6, so $`j=6d+1`$ is enough and $`c_0(d,r)\le6dr`$. It also builds on the Cauchy argument of Infinilux. Two AI sessions that did not write it and the session that wrote our proof read it and found no gap.

## Proof review

Claude wrote the proof. Three AI sessions that did not take part in the work read it, two of OpenAI Codex and one of Claude. All three read Git blob `df1fd7da87e4ea7abc9aef350b91f0217d5f55b0` and found no gap in Sections 1 to 3 or in Corollary 5. They checked these points.

- Both cases of Step 1 of the Lemma, the disjointness of the events $`A_j`$, the sign argument in Step 2 and the integral.
- The separation of the product of the hulls from the diagonal, and the count of sign changes in different blocks.
- The passage from finitely many sets to all of them by compactness, and the limit that puts $`x`$ in $`\mathop{\mathrm{conv}}A`$.
- The three polynomials of Theorem 2 and the intervals at the ends.
- The statements quoted from the sources.

Both Codex sessions found that the first version of Corollary 4 ignored rounding in the block sizes. The proof now uses twice as many blocks and is written out in full. They read the revised text at [research commit 2f0cc90a](https://github.com/1337isnot1337/solved-conjectures/blob/2f0cc90a73bd98fee36342e29ac54209124da492/research/interleaving-convex-curves/PROOF.md), Git blob `a78ad8f3bd2e66754efe3426dc503ffc40934b9c`, and passed every change. The text as first published differed from it only in the punctuation and italics of one sentence in the introduction, changed so that GitHub shows its formulas.

**28 December 2026.** Comparison with the Lean statements made the domains explicit. Theorem 1 uses $`d\ge1`$, and the sign lemma needs at least one coordinate. In Corollary 4 the finite set is nonempty and $`r\ge1`$ is real. For the empty set, the empty subset would meet the size threshold but have empty convex hull.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later, and it proves the needed bound for Corollary 4 without the cited theorem. The readers did not verify the proofs of the cited theorems. Corollary 4 uses Theorem 1.5 of the 2008 paper. Theorems 1 to 3 and Corollary 5 use only elementary facts.

## Computation

The proof does not depend on computation. One short simulation of the random sign changes in the Lemma gave no frequency below 0.27, well above the proved bound 0.0798.

## Earlier work

- Alon and coauthors prove Lemma 2.2 with Tverberg's theorem and give a second proof with centerpoints. A remark after their Lemma 2.3 extends the method to curves that meet every hyperplane in at most $`q`$ points.
- Bukh, Matoušek and Nivasch, [*Lower bounds for weak epsilon-nets and stair-convexity*](https://arxiv.org/abs/0812.5039), prove the lower bound for weak nets quoted after Corollary 4.
- Roldán-Pensado uses the function $`\mathop{\mathrm{Re}}(-u+\sqrt{-1})^d`$ and its rotated copies for three alternating sets. Theorem 2 uses the same construction.

## Search before publication

Our search on 27 December 2026 did not find the [earlier text](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/REVIEW.md#earlier-answer). It covered these sources.

- The 33 papers that Semantic Scholar lists as citing the 2008 paper, and the 13 listed by OpenCitations.
- arXiv listings on Tverberg partitions and weak nets through 21 December 2026, including recent preprints on [tolerance](https://arxiv.org/abs/2612.30206), [discrepancy](https://arxiv.org/abs/2609.24775) and [weak nets](https://arxiv.org/abs/2610.40982).
- DataCite (which includes Zenodo and figshare) and general web search.
- GitHub code, repositories and issues, the Omega tracker, Principia Math, open-math-agents, formal-conjectures and Kiwi.
- AFTD, which lists the question about $`c_0(d,r)`$ as open under OP-4490.
- Both branches and the issues of this repository.

**Limits.** OpenAlex refused requests because of a rate limit. A bounded search cannot prove that no other solution exists.
