# Review and sources for Farkas–Révész on periodic decomposition for one-parameter semigroups

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3621)

## Exact target

B. Farkas and Sz. Gy. Révész, [The periodic decomposition problem](https://arxiv.org/abs/1312.3798) (2013), in Theory and Applications of Difference Equations and Discrete Dynamical Systems, [Springer 2014](https://doi.org/10.1007/978-3-662-44140-4_8), Problem 3.33, parts 1 and 2:

> 1. Is the Kadets–Shumyatskiy theorem true for every $`n`$? That is can one drop the geometric assumptions on $`E`$ from Theorem 3.30?
> 2. What about the case of $`C_0`$-semigroups? Can one get rid of the eventual norm-continuity in Theorem 3.32?

The theorems named there are for bounded groups and semigroups. We keep this assumption, and it is needed (Remark 2 of the proof).

**What is answered.** Both parts, with yes, for all $`n`$ and all real or complex Banach spaces.

**What is not answered.** Part 3 asks what can be said for semigroups that are continuous only in a weaker sense. Remark 3 of the proof gives one example where the statement fails, and no general answer.

## Proof review

Two Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. They read the version with Git blob [`75af06439a22970aaab881beb34cf64ff6abf947`](https://github.com/1337isnot1337/solved-conjectures/blob/c4ce610431d180fd6c10b7c045587c9d182e2de9/research/periodic-decomposition-semigroups/PROOF.md). The published version (blob `40557720765f488d6f42b9efdae6e738bce2d291`) differs from it in two places that the readers suggested. Lemma 2 now says that the Banach limit is extended to complex scalars, and Remark 3 now says that the supports of the functions $`\varphi_k`$ do not contain $`0`$. The readers checked these points.

- Lemma 2: the averaging operators need not commute with each other, and equal periods are allowed.
- Lemma 3: uniform convergence of the averages for irrational quotients, and the three bounds.
- Step 1: the modulus of continuity does not depend on the functional, the set of functions is compact, and this gives a totally bounded orbit.
- Step 2: every vector in the closed span of the orbit has a relatively compact orbit, the mean ergodic projections exist there, and the induction stays inside this space.
- The reductions for zero and negative $`t_j`$, and the three remarks.

One reader compared the quoted problem with the text of the survey on arXiv. Neither checked the theorems of the survey that we only cite.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

We looked for earlier answers on 27 December 2026 in these places.

- Works that cite the survey, Farkas’s note [arXiv:1401.1226](https://arxiv.org/abs/1401.1226) or the paper of Kadets and Shumyatskiy, as listed by Semantic Scholar, Crossref and OpenCitations. Of the 2023 paper “Sums and products of periodic functions” we saw only the title.
- arXiv, DataCite with Zenodo, and web searches.
- Hexagon, the public Kiwi collection with all its branches, the Left to Solve index and this collection.
- GitHub code search for “Kadets Shumyatskiy”, “periodic decomposition problem” and “Farkas Révész periodic decomposition” (no hits), and issues and pull requests on GitHub.

None gave an answer. This is a bounded search and does not rule out unindexed work. We did not see the full text of the paper of Kadets and Shumyatskiy (2001) and quote its theorem from the survey.
