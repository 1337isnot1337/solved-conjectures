# Review and sources for Swanepoel’s conjecture on infinite midpoint sets

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3526)

## Exact target

[K. J. Swanepoel, *Midpoint sets contained in the unit sphere of a normed space*](https://arxiv.org/abs/1006.1049), Studia Scientiarum Mathematicarum Hungarica 48 (2011), 180–192, [doi 10.1556/sscmath.48.2011.2.1165](https://doi.org/10.1556/sscmath.48.2011.2.1165). Conjecture 1 on page 2 of the preprint: "There exists a strictly convex, smooth 4-dimensional Minkowski space admitting an infinite M-set." Theorem 1 of that paper covers dimension $`2`$, Theorem 4 covers dimension $`3`$, and Theorem 5 gives finite M-sets of every size in dimension $`4`$. Conjecture 2 of the paper is a different question and is not treated here. We read the preprint and did not compare its wording with the journal version.

## Proof review

One Claude Opus 5.6 session wrote the proof. Three sessions that took no part in writing it read it in full on 27 December 2026, one OpenAI Codex session and two Claude Opus 5.6 sessions. All read [this version](https://github.com/1337isnot1337/solved-conjectures/blob/58817db66abd05f136d53ed012a9686dccd27aba/research/infinite-midpoint-sets/PROOF.md), Git blob `b8c567d08481be7b4d76d4e90ef6477a238a14a5`. All passed the theorem and Proposition 2 and asked for no change. The published version differs only in notation: one sign in a display and one title in the references are typed differently, so that GitHub shows them. The readers checked these points.

- The signs in Lemma 4, and the terms with an index above both elements of $`I`$ in Lemma 5.
- Compactness and continuity in Lemma 6 when one or both indices go to infinity.
- The constants in Lemma 7 and the strict inequality needed for the extension theorem.
- Smoothness and strict convexity of the unit ball, and that the points of the M-set lie outside it.
- The Gram matrix argument in Proposition 2.

Two of the readers compared Theorem 3 with Theorem 1.10 of the preprint of Azagra and Mudarra and the target with Swanepoel's Conjecture 1. The third took the extension theorem as quoted. None of them searched for earlier work. There is no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Numerical test

The proof does not depend on computation. A [small program](https://github.com/1337isnot1337/solved-conjectures/blob/58817db66abd05f136d53ed012a9686dccd27aba/research/infinite-midpoint-sets/check.py) tests Lemma 5 in exact arithmetic for the first seven indices. All 812 ordered pairs passed.

## Result used

- D. Azagra, C. Mudarra, *Whitney extension theorems for convex functions of the classes* $`C^1`$ *and* $`C^{1,\omega}`$ ([arXiv 1507.03931](https://arxiv.org/abs/1507.03931)), Proceedings of the London Mathematical Society (3) 114 (2017), 133–158, Theorem 1.10.

## Earlier work

Searches on 27 December 2026 found no proof, no disproof and no competing claim. They covered these places.

- Crossref, which lists no citation of Swanepoel's paper, and OpenAlex.
- DataCite with Zenodo and arXiv records, and general web search for the title, the conjecture and the terms M-set and midpoint set.
- The full text of the Kiwi collection with its archive and branches, the Yachi branches, the indexed catalogues of `wispiANt/lean-proofs`, `alvinhhh/solved-conjectures`, Principia, Omega, AFTD and Shalunov, and both branches, the issues and the pull requests of this repository.

Semantic Scholar refused the request for the list of citing papers. A result that uses other words for the same question could have been missed.
