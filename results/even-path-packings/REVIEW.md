# Review and sources for Füredi, Riet and Tyomkyn on packings of even paths

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3515)

## Exact target

[Z. Füredi, A.-E. Riet, M. Tyomkyn, *Completing partial packings of bipartite graphs*](https://arxiv.org/abs/1007.4287), Journal of Combinatorial Theory, Series A 118 (2011), 2463–2473, [doi 10.1016/j.jcta.2011.06.009](https://doi.org/10.1016/j.jcta.2011.06.009). The conjecture is in Section 12 of version 3 of the preprint. The authors add that odd lengths fail for $`K_{2,m}`$, that the case $`k=1`$ was first proved by Füredi and Lehel, and that they think they can also prove $`k=2`$. The question about trees is in the same section. We read the preprint and did not compare its wording with the journal version.

The conjecture is a statement for every $`k`$, so one value of $`k`$ is enough to refute it. The case $`k=5`$ stays open as a separate question.

## Proof review

One Claude Opus 5.6 session wrote the proof. Three sessions that took no part in writing it read it in full on 27 December 2026, two Claude Opus 5.6 sessions and one OpenAI Codex session. All read [this version](https://github.com/1337isnot1337/solved-conjectures/blob/3094fdced36ef6f7a765f8789e0a7d87d0c806ab/research/even-path-packings/PROOF.md), Git blob `670c20fca944f3d2eede300c4cc9c61b02376673`, which is the version published here. All passed both theorems. They checked these points.

- The length count in the claim: a path of length $`2k`$ must meet all blocks, with two edges in one outer block and three in the other.
- The step from a small maximal collection to an additional path, and the bound $`(m-1)/4`$.
- The two stages for $`k\le4`$, the properties P0 to P2, the common positions and the degree argument in Lemma 3, and every path in Proposition 4.

One reader wrote a separate program that listed all paths of the given length in small cases of the counterexample, and found the ends as claimed. All three compared the target with Section 12 of the preprint. The remark that the counterexamples are bipartite came from the readers.

There is no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Numerical test

The proof does not depend on computation. A [small program](https://github.com/1337isnot1337/solved-conjectures/blob/3094fdced36ef6f7a765f8789e0a7d87d0c806ab/research/even-path-packings/check.py) tests the claim about path ends in small cases and searches the patterns in Proposition 4 for $`k=2,3,4`$.

## Earlier work

Searches on 27 December 2026 found no proof, no counterexample and no competing claim. They covered these places.

- The papers that Semantic Scholar lists as citing the source. The only later one is [*On deficiency problems for graphs*](https://arxiv.org/abs/2102.04389). Crossref counts one citation.
- DataCite with Zenodo and arXiv records, and general web search for the title and the statement.
- The full text of the Kiwi collection with its archive and branches, the Yachi branches, the indexed catalogues of `wispiANt/lean-proofs`, `alvinhhh/solved-conjectures`, Principia, Omega, AFTD and Shalunov, and both branches, the issues and the pull requests of this repository.

A result that uses other words for the same question could have been missed.
