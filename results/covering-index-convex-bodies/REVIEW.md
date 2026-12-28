# Review and sources for Bezdek and Khan on the covering index

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3581)

## Exact targets

[K. Bezdek, M. A. Khan, *On the covering index of convex bodies*](https://arxiv.org/abs/1503.03111), Aequationes Mathematicae 90 (2016), 879–903, [doi 10.1007/s00010-016-0409-z](https://doi.org/10.1007/s00010-016-0409-z). We used version 4 of the preprint and did not compare its wording with the journal version.

- **Problem 1.** "Either prove that coin is upper semicontinuous on $`\mathcal K^d`$ or construct a counterexample." The space of convex bodies carries the Banach–Mazur distance. The paper proves lower semicontinuity.
- **Problem 2.** Prove or disprove $`\max_i\mathop{\mathrm{coin}}(K_i)\le\mathop{\mathrm{coin}}(K_1+\dots+K_n)`$ for $`d`$-dimensional convex bodies, for some $`d\ge2`$. "If this does not hold, one can try proving the following weaker lower bound", with the minimum in place of the maximum.
- **Problem 3.** "For any $`d`$-dimensional convex body $`K`$, prove or disprove that $`\mathop{\mathrm{coin}}(K)\le\mathop{\mathrm{coin}}(B^d)`$ holds."

The three problems appear again in M. A. Khan's thesis (University of Calgary, 2017), and Problem 3 in the survey [*The geometry of homothetic covering and illumination*](https://arxiv.org/abs/1602.06040).

Problem 3 asks about all dimensions at once, so the counterexamples for $`d\ge26`$ answer it. They do not show in which dimensions the ball is the maximizer.

## Proof review

One Claude Opus 5.6 session wrote the proof. Two sessions that took no part in writing it read it in full on 27 December 2026, one Claude Opus 5.6 session and one OpenAI Codex session. Both read [this version](https://github.com/1337isnot1337/solved-conjectures/blob/1dd1d3110789459978091846e370287a1af86cfc/research/covering-index-bezdek-khan/PROOF.md), Git blob `f73c07b652b65299e8e086064459fe514806b992`, passed both theorems and found no gap. They checked these points.

- All types of pairs of boundary points in Lemma 2, and the step from there to the part of the boundary that one copy can cover.
- The copy that contains the centre in Lemma 3, and the value $`49/4`$ where the bounds for few and for many copies meet.
- The identity $`K_s+(-K_s)=2H`$ and the passage to higher dimensions.
- The measure on the disc and the tangent argument for the products.
- The covering of the sphere by caps, every numerical constant in Proposition 11, and the step from $`d`$ to $`d+1`$.
- The three problems and the definition in the source.

One reader also ran a separate small program on the pairs in Lemma 2, on random copies, and on the dimension $`26`$.

The published version differs from the version they read in two ways. The operator names are typed differently, so that GitHub shows them. One remark in Section 5 now says that a cited bound concerns the illumination number, as one reader suggested.

There is no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Numerical test

The proof does not depend on computation. A [small program](https://github.com/1337isnot1337/solved-conjectures/blob/1dd1d3110789459978091846e370287a1af86cfc/research/covering-index-bezdek-khan/check.py) repeats the inequalities for the hexagons in exact rational arithmetic on random samples, and the numerical estimates for the ball in floating point.

## Earlier work

Searches on 27 December 2026 found no answer to any of the three problems and no competing claim. They covered these places.

- arXiv listings for the covering index, covering functionals, homothetic covering and illumination of convex bodies up to December 2026. The later papers that were opened do not treat these problems.
- DataCite with Zenodo and arXiv records, and general web search for the title, the terms and the statements.
- The full text of the Kiwi collection with its archive and branches, the Yachi branches, the indexed catalogues of `wispiANt/lean-proofs`, `alvinhhh/solved-conjectures`, Principia, Omega, AFTD and Shalunov, and both branches, the issues and the pull requests of this repository.

A result that uses other words for the same questions could have been missed. OpenAlex counts eight papers that cite the source, but its daily limit kept us from getting the list, and Semantic Scholar and OpenCitations gave no list either. zbMATH has the paper as [Zbl 1352.52026](https://zbmath.org/1352.52026) and returned no citing papers.
