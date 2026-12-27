# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Where the questions come from

- C. A. De Bernardi, T. Russo, Ş. Sezgek and J. Somaglia, *Packings in classical Banach spaces*, [`arXiv:2602.12934v2`](https://arxiv.org/abs/2602.12934v2) (18 February 2026).
  - [Problem 7.1, p. 37](https://arxiv.org/pdf/2602.12934v2.pdf#page=37): "What is the exact value of $`\gamma(\ell_1\oplus_2\mathbb R)`$? Does it coincide with $`\gamma^*(\ell_1\oplus_2\mathbb R)`$? Further, what are the values of $`\gamma(\ell_1\oplus_2\ell_2)`$ and $`\gamma^*(\ell_1\oplus_2\ell_2)`$?"
  - Problem 7.2, p. 37: "What are the values of $`\gamma(\ell_1\oplus_2\ell_1)`$ and $`\gamma^*(\ell_1\oplus_2\ell_1)`$?" On p. 38 the authors add that "it would also be interesting to study the (continuous) function" $`p\mapsto\gamma^*(\ell_1\oplus_p\ell_1)`$ and ask: "is it true that it attains its maximum in $`p=2`$?"
  - Definition 2.4: the two constants. We use the same definitions.
  - Example 3.6: $`\gamma(\ell_1\oplus_2\mathbb R)\gt1`$, by a point of local uniform rotundity.
  - The comments after the two problems give $`\gamma^*\le\sqrt2`$ for the three spaces.
  - Comment after Problem 7.2: $`\gamma^*=1`$ for $`\ell_1\oplus_p\ell_1`$ if $`p=1`$ or $`p=\infty`$.
  - Theorem 4.2: $`\gamma^*=1`$ for octahedral spaces of suitable density. The step along an unused coordinate of $`\ell_1`$ in our proof is the idea of that proof.

The proof uses no other results. The remark on the hexagonal lattice is classical.

## Prior-art search, 27 December 2026

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues and pull requests by arXiv number and terms | only our results on Problems 7.4 and 7.5 |
| arXiv | "simultaneous packing and covering", newest first, and versions of the source | nothing after the source paper. Version 2 is the latest version |
| Semantic Scholar | papers citing the source | one, [`2604.15092`](https://arxiv.org/abs/2604.15092), about tilings and coverings of $`\ell_1`$. It does not treat these sums |
| Later paper by the same group | [`2609.29279`](https://arxiv.org/abs/2609.29279), polyhedral spaces and tilings | does not treat these sums |
| Talks by T. Russo | slides from [2025](https://www.uibk.ac.at/mathematik/personal/russo/dateien/talks/2025_sevilla.pdf) and [2026](https://www.uibk.ac.at/mathematik/personal/russo/dateien/talks/2026_vlachovice.pdf), as shown by a search engine | both list these values as open. The 2026 file could not be downloaded by script |
| Crossref, DataCite, OpenAlex | packing, covering, constant, Banach, octahedral, Kottman, and the authors' names | no solution |
| GitHub issues and code | `2602.12934` and terms | our repository and feed archives. [`10m-u/open-problems-catalog`](https://github.com/10m-u/open-problems-catalog) lists Problem 7.1 as Q1842, open, last checked on 6 October 2026 |
| Hexagon, Palomar, OpenAI manuscript index, Omega Institute, Principia Math, `open-math-agents`, `formal-conjectures`, Justin Sun Prize | packing, covering, octahedral, Kottman | no match on these questions |
| Web search | the spaces, the authors and the values | no solution found |
