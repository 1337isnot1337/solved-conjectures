# Review and sources for the triangle-stabbing constant

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3392)

## Exact target

B. Bukh, J. Matoušek and G. Nivasch, [*Stabbing simplices by points and flats*](https://arxiv.org/pdf/0804.4464#page=4), Discrete Comput. Geom. 43 (2010), 321–338, define $`c_{d,k}`$ by the statement that for every set of $`n`$ points in $`\mathbb R^d`$ some $`k`$-flat meets at least $`c_{d,k}n^{d-k+1}-O(n^{d-k})`$ of the $`(d-k)`$-simplices spanned by the set. They write:

> The problem is to determine the maximum values of the constants $`c_{d,k}`$.

- **Lower estimate.** Theorem 1.6 of that paper gives $`c_{d,d-2}\ge\frac1{24}\bigl(1-(2d-1)^{-2}\bigr)`$.
- **Expected answer.** Of the point set in their Theorem 1.3 they [write](https://arxiv.org/pdf/0804.4464#page=14): “We suspect that the construction in Theorem 1.3 also witnesses sharpness of Theorem 1.6. But, to our embarrassment, we have been unable to find even the line that stabs most triangles in this construction for d = 3.”

**Scope.** The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stabbing-triangles-flats/PROOF.md) shows that Theorem 1.6 is sharp for every $`d\ge2`$, so it determines $`c_{d,d-2}`$. The new part is the upper estimate. The point set is a stretched diagonal whose growth we choose ourselves. We do not claim the statement for the exact parameters of Theorem 1.3. The constants $`c_{d,k}`$ with $`1\le k\le d-3`$ stay open.

**Definition.** The 2010 paper speaks of arbitrary point sets and we speak of sets in general position. Theorem 1.6 holds for arbitrary sets and our example is in general position, so the constant is the same for both.

## Known cases

- $`d=2`$: $`1/27`$. The lower estimate is due to Boros and Füredi, the example to Bukh, Matoušek and Nivasch.
- $`d=3`$: $`1/25`$. I. Daum-Sadon and G. Nivasch, [*Upper bounds for stabbing simplices by a line*](https://arxiv.org/abs/2001.00782), Discrete Appl. Math. 304 (2021), 248–259, report that Bukh had claimed this value without details. They obtain it for two point sets with analytical software.
- $`d\ge4`$: a [note of December 2026](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/discrete-geometry-and-tilings/s0305-triangle-stabbing-dimension-deficit/PROOF.md) in a public repository shows that $`\frac1{24}-c_{d,d-2}`$ has order $`d^{-2}`$. It states that it gives no exact value.

**Theorem 2.** The statement on the depth of $`(d-2)`$-flats is a case of a conjecture of B. Bukh and G. Nivasch, [*Upper bounds for centerlines*](https://arxiv.org/abs/1107.3421), J. Comput. Geom. 3 (2012), 20–30. They proved it for lines, which covers $`d=3`$, and mention a sketch of a proof for all flats with another point set. We present Theorem 2 as a consequence of our argument and not as a separate new result.

## Proof review

Claude wrote the proof. Three other sessions that took no part in the work read the full text: two Claude sessions and one OpenAI Codex session. They found no gap in the main argument.

- All three read Git blob `8a429f0c76aea2d7d89f63ec9c9152ccb9952cd6` ([research commit 84b4ee9e](https://github.com/1337isnot1337/solved-conjectures/blob/84b4ee9ee76ea76c8d0b53b7e5dff944e019287f/research/stabbing-triangles-flats/PROOF.md)).
- The Codex reader asked for three small additions: general position for at most $`d`$ points, the case in which no point lies outside the exceptional set, and the case of at most one such point in Theorem 2. A separate sweep of the pull request found the last two cases independently.
- They are in blob `2dcadec8653be6458a445203d629d2d1c22c9680` ([research commit 032d5be2](https://github.com/1337isnot1337/solved-conjectures/blob/032d5be242a51072bda0fb829d8ccb9899749655/research/stabbing-triangles-flats/PROOF.md)). All three readers then compared the two versions and confirmed the additions.

The readings covered these points.

- Lemma 4 with the count of dimensions, also for $`d=2`$.
- The choice of $`\theta`$, the number of critical ranks in Lemma 5 and that $`K`$ depends only on $`d`$.
- Lemma 6 along a block, and both cases of Lemma 7 including $`a=0`$.
- The dominant term, the estimate (3) and the passage to projections with vanishing minors.
- Triangles with two or three points in one block, the identity for transitive triples and the final constant.
- Theorem 2 with its additive term.

The published text differs from the second blob only in the line with the authors and date and in the delimiters of inline formulas. A script confirmed this.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [partial Lean formalization](FORMALIZATION.md) was added later. The readers did not check the cited theorems at their sources. The value of $`c_{d,d-2}`$ uses Theorem 1.6 of the 2010 paper for the lower estimate.

## Computation

The proof does not depend on computation. As a plausibility test, a script drew 400 random flats for each of $`d=2,3,4,5`$ with $`n=30`$ in a limit model of the point set. Every flat satisfied the claim on blocks and the bound on the number of triangles.

## Search for earlier resolutions

No exact value for $`d\ge4`$ was found on 27 December 2026. The search covered these sources.

- Papers that cite the 2010 paper (58 in Semantic Scholar), the paper on centerlines (4) and the paper on lines (1).
- arXiv queries on stabbing simplices, center flats, the First Selection Lemma and the stretched diagonal, and general web search.
- DataCite (which includes Zenodo, figshare and Valency Hub).
- hexagonmath.org, the Palomar registry, OpenAI's manuscript index, the Omega tracker, Principia Math, open-math-agents, formal-conjectures, Kiwi and AFTD.
- Both branches and the issues of this repository.

**Limits.** OpenAlex was not available. A bounded search cannot prove that no other solution exists.
