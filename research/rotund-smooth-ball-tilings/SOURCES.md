# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Primary source

C. A. De Bernardi, T. Russo and J. Somaglia, *Lattice tilings of Hilbert spaces*, [`arXiv:2505.04267v1`](https://arxiv.org/abs/2505.04267) (2025), published in [Trans. Amer. Math. Soc.](https://doi.org/10.1090/tran/9826).

- [Problem 6.5, p. 24](https://arxiv.org/pdf/2505.04267v1.pdf#page=24): "Does there exist a rotund and/or smooth normed space $`X`$ that admits a tiling by balls?" We answer it with one space that has both properties.
- T. Russo's 2025 talks ask the question for strictly convex or smooth Banach spaces, for example in [these slides](https://www.uibk.ac.at/mathematik/personal/russo/dateien/talks/2025_vlachovice.pdf). We do not answer that version.

## Known results around the problem

These are quoted from the [introduction of the source, p. 2](https://arxiv.org/pdf/2505.04267v1.pdf#page=2).

- V. Klee, E. Maluta and C. Zanco, *Tiling with smooth and rotund tiles*, Fund. Math. 126 (1986), 269–290: a separable normed space has no tiling by rotund bodies.
- V. Klee and C. Tricot, *Locally countable plump tilings are flat*, Math. Ann. 277 (1987), 315–325: a separable Banach space has no tiling by smooth bounded convex bodies.
- C. A. De Bernardi and L. Veselý, *Tilings of normed spaces*, Canad. J. Math. 69 (2017), 321–337: Fréchet smooth and locally uniformly rotund Banach spaces have no tiling by balls. A normed space whose unit ball has a locally uniformly rotund point has no tiling by balls with radii bounded below. So the unit ball of our space has no such point.
- V. Klee, *Dispersed Chebyshev sets and coverings by balls*, Math. Ann. 257 (1981), 251–260: $`\ell_1(\Gamma)`$ has a disjoint tiling by unit balls when $`\Gamma^\omega=\Gamma`$, and a disjoint tiling by convex sets needs density at least $`\mathfrak c`$ (Proposition 3.3). The idea of covering a point $`x`$ by the ball centred at $`x+e`$ with a new unit vector $`e`$ comes from this paper.

None of these theorems is used in the proof. Klee's density bound is used only for the remark that $`\mathfrak c`$ is the smallest possible density of a disjoint example.

## Prior-art search, 27 December 2026

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues, pull requests, `main` and `research`, by arXiv number and terms | no earlier work |
| arXiv | tilings in Banach and normed spaces, newest first | [`arXiv:2609.35180`](https://arxiv.org/abs/2609.35180), on disjoint tilings of $`\ell_1(\kappa)`$ by star-shaped bodies, and [`arXiv:2604.15092`](https://arxiv.org/abs/2604.15092), on $`\ell_1`$. Neither treats rotund or smooth balls |
| Semantic Scholar | papers citing the source | four papers: [`2609.29279`](https://arxiv.org/abs/2609.29279), [`2604.15092`](https://arxiv.org/abs/2604.15092), [`2602.12934`](https://arxiv.org/abs/2602.12934) and [`2601.03131`](https://arxiv.org/abs/2601.03131). None resolves the problem |
| DataCite, Crossref, Zenodo | tiling, balls, rotund, strictly convex, smooth, author names | no match beyond the papers above |
| GitHub code, repositories and issues | arXiv number, terms | [`10m-u/open-problems-catalog`](https://github.com/10m-u/open-problems-catalog) lists Problems 6.1 to 6.3 of the source, not 6.5 |
| Hexagon, Palomar, OpenAI manuscript index, Omega tracker, Left to Solve, Principia Math, Sun Prize submissions, `formal-conjectures` | terms, arXiv number | no match |
| MathOverflow and web search | statement of the problem and of the theorem | no solution found |

Limits: the preprint of the 2017 paper of De Bernardi and Veselý could not be opened by an automated request, so its theorems are quoted from the 2025 paper. OpenAlex was unavailable because of a rate limit.
