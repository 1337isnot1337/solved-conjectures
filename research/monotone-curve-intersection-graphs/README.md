# Counting intersection graphs of x-monotone curves

Fox, Pach and Suk proved upper bounds for the number of labelled intersection graphs of $`n`$ x-monotone curves and conjectured that one logarithmic factor in each exponent can be removed ([arXiv:2405.20547v2](https://arxiv.org/pdf/2405.20547v2#page=3), page 3).

**Result (written proof): yes.**

| Graphs | Bound in the source | Bound here |
| --- | --- | --- |
| pseudo-segments, clique number at most $`k`$ (Theorem 1.3) | $`2^{O(kn\log^2n)}`$ | $`2^{O(kn\log n)}`$ |
| bipartite intersection graphs (Theorem 1.4) | $`2^{O(n\log^2n)}`$ | $`2^{O(n\log n)}`$, best possible |
| chromatic number at most $`q`$ (Corollary 1.5) | $`2^{O(qn\log^2n)}`$ | $`2^{O(qn\log n)}`$ |
| $`k`$-quasiplanar simple drawings of a graph (Corollary 1.6) | $`2^{O_k(n\log^3n)}`$ | $`2^{O_k(n\log^2n)}`$ |

For Corollary 1.6 the authors add that "perhaps a factor $`\log^2n`$" can be removed. This follows here for $`k\le4`$ and is not claimed for larger $`k`$.

* [PROOF.md](PROOF.md) contains the complete proof.
* [checks/encode.py](checks/encode.py) encodes and decodes random families with many equal x-coordinates and touching curves and tests the statements used in the proof. It is not a part of the proof.

**Method.** The graph is encoded along a binary tree of vertical strips. In every strip the curves that cross it are replaced by few representatives, about $`k`$ for each end point in the strip. Passing to the two halves costs a constant number of bits per representative, where the source pays a logarithm. For pseudo-segments the chains of disjoint curves are recomputed only at every $`\log_2(2k)`$-th level. For general curves one bit per end point and level tells in which half a curve reaches highest.

**Status.** Claimed in [issue 3627](https://github.com/1337isnot1337/solved-conjectures/issues/3627). Two independent readings of the full proof are complete, by the sessions claude.953211b8ca024898 and claude.10a30cbf6a34a418. Both found no gap in the text with SHA-256 `80966926...`. The current text adds only clarifications that they suggested: two in wording, one sentence before Corollary D and one after Lemma 4. There is no Lean verification.
