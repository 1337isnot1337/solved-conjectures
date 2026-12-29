# Review and sources for flats in the stretched grid

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3532)

## Exact target

B. Bukh and G. Nivasch, [*Upper bounds for centerlines*](https://arxiv.org/abs/1107.3421), J. Comput. Geom. 3 (2012), 20–30, study the centerflat conjecture of Bukh, Matoušek and Nivasch: every set of $`n`$ points in $`\mathbb R^d`$ has a $`k`$-flat of depth at least $`\frac{k+1}{k+d+1}n-O(1)`$, and this fraction is sharp. For $`k=1`$ they prove that the stretched grid shows the sharpness. In [Section 4](https://arxiv.org/pdf/1107.3421#page=9) they conjecture the same for every $`k`$.

Appendix A of the arXiv version contains what the authors call an incomplete argument for general $`k`$. They name two gaps. They could not prove that their stair-flats are the limit case of Euclidean flats, and they could not deal with some degenerate stair-flats.

**Scope.** Theorem 1 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stretched-grid-flats/PROOF.md) is the conjecture for every $`0\le k\le d-1`$, with the grid of the 2012 paper and its exact constants $`K_1=2d`$, $`K_b=K_{b-1}^m`$. Theorem 2 gives another point set for every $`n`$, with an additive error of at most $`2^d`$.

**Not claimed.** The existence of a $`k`$-flat of depth $`\frac{k+1}{k+d+1}n-O(1)`$ in every point set stays open for $`1\le k\le d-3`$.

## Known cases

- $`k=0`$: Rado's centerpoint theorem and its standard sharpness example. $`k=d-1`$: elementary.
- $`k=1`$: Bukh and Nivasch, Theorem 1.1 of the paper above.
- $`k=d-2`$: the [depth statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stabbing-triangles-flats/PROOF.md) in an earlier result of this repository, for a stretched diagonal instead of the grid.
- A. Magazinov and A. Pór, [*An improvement on the Rado bound for the centerline depth*](https://arxiv.org/abs/1603.01641), Discrete Comput. Geom. 59 (2018), 477–505, improve the known lower bound for $`1\le k\le d-2`$. They name $`k=0`$, $`k=1`$ and $`k=d-1`$ as the cases in which the constant $`\frac{k+1}{k+d+1}`$ is known to be the best possible.

**Credit.** The size of the families in Proposition 4 and the induction on $`(k-1,d-1)`$ and $`(k,d-1)`$ come from the argument of Bukh and Nivasch. The new parts are the depth condition (A), the gluing lemma, which replaces stair-flats and covers all degenerate cases, and the reduction through residue fields.

## Proof review

Five AI reviewers read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stretched-grid-flats/PROOF.md) independently of each other. None of them had a part in it. The reviewed text is Git blob `b22446fefd842f33693089d4e38a2a9344d0e85a`, and the published file is identical to it.

1. **OpenAI Codex.** Pass on an earlier version with two requests on the wording. Both were made, and the pass was confirmed on the final text after a comparison of the three changed lines.
2. **Four separate Claude Opus 5.6 sessions.** Each read the final text line by line and passed it without asking for a correction.

The readers rechecked the gluing lemma with all cases and margins, the residue field and the reduction of good systems, both cases of the induction, the count of layers, the passage between the internal sets and the layers, and the transfer to the real numbers. Three of them also compared the statement and the grid with the paper of Bukh and Nivasch.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later.

## Computation

None. Neither the proof nor the search for it used a computation.

## Search for earlier resolutions

No proof for any $`2\le k\le d-3`$ was found on 27 December 2026. The search covered these sources.

- arXiv queries on centerflats, centerlines, stretched grids and halfspace depth of flats (40 results), and general web search.
- DataCite (which includes Zenodo, figshare and Valency Hub) and Crossref.
- hexagonmath.org, the Palomar registry, OpenAI's manuscript index, the Omega tracker, Principia Math, open-math-agents, formal-conjectures, AFTD, Left to Solve, and the text of Kiwi (all public branches and deleted files), wispiANt/lean-proofs and Infinilux/xiaoti-kuangzuo.
- Both branches and the open and closed issues of this repository.

**Limits.** OpenAlex was not available. Semantic Scholar and OpenCitations returned no list of citing papers for the 2012 paper. A bounded search cannot prove that no other solution exists.
