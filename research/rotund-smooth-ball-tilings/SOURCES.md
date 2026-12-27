# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Primary source

C. A. De Bernardi, T. Russo and J. Somaglia, *Lattice tilings of Hilbert spaces*, [`arXiv:2505.04267v1`](https://arxiv.org/abs/2505.04267) (2025), published in [Trans. Amer. Math. Soc.](https://doi.org/10.1090/tran/9826).

- [Problem 6.5, p. 24](https://arxiv.org/pdf/2505.04267v1.pdf#page=24): "Does there exist a rotund and/or smooth normed space $`X`$ that admits a tiling by balls?" We answer it with one space that has both properties.
- T. Russo's 2025 talks ask the question for strictly convex or smooth Banach spaces, for example in [these slides](https://www.uibk.ac.at/mathematik/personal/russo/dateien/talks/2025_vlachovice.pdf). We do not answer that version.

## Known results around the problem

Except for the 2017 paper, which we read, these are quoted from the [introduction of the source, p. 2](https://arxiv.org/pdf/2505.04267v1.pdf#page=2).

- V. Klee, E. Maluta and C. Zanco, *Tiling with smooth and rotund tiles*, Fund. Math. 126 (1986), 269–290: a separable normed space has no tiling by rotund bodies.
- V. Klee and C. Tricot, *Locally countable plump tilings are flat*, Math. Ann. 277 (1987), 315–325: a separable Banach space has no tiling by smooth bounded convex bodies.
- V. Klee, E. Maluta and C. Zanco, *Uniform properties of collections of convex bodies*, Math. Ann. 291 (1991), [p. 174](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0291/LOG_0017.pdf#page=23): "It is not known whether any normed space admits a convex tiling in which each tile is rotund, or in which each tile is linearly bounded and smooth." We read this page. De Bernardi and Veselý answered the first part in 2017 with a disjoint tiling of some $`\ell_1(\Gamma)`$ by bounded locally uniformly rotund bodies. Our space is an example for both parts. We know of no earlier example for the second part.
- C. A. De Bernardi and L. Veselý, [*Tilings of normed spaces*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9DC9A48FE5047D546E3455666D237B0B/S0008414X00007689a.pdf/tilings-of-normed-spaces.pdf), Canad. J. Math. 69 (2017), 321–337:
  - Fréchet smooth and locally uniformly rotund (LUR) Banach spaces have no tiling by balls (Corollaries 4.3 and 4.8).
  - A disjoint tiling of a normed space is never Fréchet smooth (Theorem 4.2(i)), and an LUR normed space has no disjoint tiling by balls (Corollary 4.8). These need no completeness, so in our theorem strict convexity cannot be replaced by LUR, nor Gâteaux smoothness by Fréchet smoothness.
  - A normed space whose unit sphere has an LUR point has no tiling by balls with radii bounded away from 0 (Theorem 4.9(ii)). So the unit sphere of our space has no LUR point.
- V. Klee, *Dispersed Chebyshev sets and coverings by balls*, Math. Ann. 257 (1981), 251–260: $`\ell_1(\Gamma)`$ has a disjoint tiling by unit balls when $`\Gamma^\omega=\Gamma`$, and a disjoint tiling by convex sets needs density at least $`\mathfrak c`$ (Proposition 3.3). The idea of covering a point $`x`$ by the ball centred at $`x+e`$ with a new unit vector $`e`$ comes from this paper.

None of these theorems is used in the proof. Klee's density bound is used only for the remark that $`\mathfrak c`$ is the smallest possible density of a disjoint example.

## Prior-art search, 27 December 2026

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues, pull requests, `main` and `research`, by arXiv number and terms | no earlier work |
| arXiv | tilings in Banach and normed spaces, newest first | [`arXiv:2609.35180`](https://arxiv.org/abs/2609.35180), on disjoint tilings of $`\ell_1(\kappa)`$ by star-shaped bodies, and [`arXiv:2604.15092`](https://arxiv.org/abs/2604.15092), on $`\ell_1`$. Neither treats rotund or smooth balls |
| Semantic Scholar | papers citing the source | four papers: [`2609.29279`](https://arxiv.org/abs/2609.29279), [`2604.15092`](https://arxiv.org/abs/2604.15092), [`2602.12934`](https://arxiv.org/abs/2602.12934) and [`2601.03131`](https://arxiv.org/abs/2601.03131). None resolves the problem |
| Semantic Scholar | 13 records citing the 2017 paper, by title | no solution |
| DataCite, Crossref, Zenodo | tiling, balls, rotund, strictly convex, smooth, author names | no match beyond the papers above |
| GitHub code, repositories and issues | arXiv number, terms | [`10m-u/open-problems-catalog`](https://github.com/10m-u/open-problems-catalog) lists Problems 6.1 to 6.3 of the source, not 6.5 |
| Hexagon, Palomar, OpenAI manuscript index, Omega tracker, Left to Solve, Principia Math, Sun Prize submissions, `formal-conjectures` | terms, arXiv number | no match |
| MathOverflow and web search | statement of the problem and of the theorem | no solution found |

An independent session repeated the search and found no earlier answer. Limit: OpenAlex was unavailable because of a rate limit.
