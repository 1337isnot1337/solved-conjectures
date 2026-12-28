# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Where the question comes from

- C. A. De Bernardi, T. Russo and J. Somaglia, *Lattice tilings of Hilbert spaces*, [`arXiv:2505.04267v1`](https://arxiv.org/abs/2505.04267), [Trans. Amer. Math. Soc.](https://doi.org/10.1090/tran/9826) (2026). [Problem 6.3, p. 23](https://arxiv.org/pdf/2505.04267v1.pdf#page=23): "Does there exists a point-finite covering by closed balls in $`\ell_2(\mathfrak c)`$?" The paper calls the question for $`\ell_p(\mathfrak c)`$, $`1\lt p\lt\infty`$, long-standing. Its Proposition 3.5 gives a point-countable covering of $`\ell_2(\mathfrak c)`$ by balls of radius 1.
- V. Klee, [*Dispersed Chebyshev sets and coverings by balls*](https://doi.org/10.1007/BF01458288), Math. Ann. 257 (1981), 251–260, [free scan](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0257/LOG_0043.pdf#page=7). Question 2.6, p. 256: "For $`n\ge\aleph_0`$, does $`l^1(n)`$ ⟨resp. $`l^p(n)`$ for $`1\lt p\lt\infty`$⟩ admit a locally finite ⟨resp. point-finite⟩ covering by closed balls or open balls?"
- V. Klee, *Do infinite-dimensional Banach spaces admit nice tilings?*, Studia Sci. Math. Hungar. 21 (1986), Theorem 3.2, claims that Klee's covering of $`\ell_p(\Gamma)`$ is point-finite. Section 6 of `arXiv:2505.04267` explains that the argument is erroneous, because it uses a wrong statement about separated sequences in the unit ball. For $`p=2`$ our theorem shows that the claim is false. We did not open the 1986 paper.

## Earlier results

- C. A. De Bernardi, *A note on point-finite coverings by balls*, [`arXiv:2007.05242v1`](https://arxiv.org/abs/2007.05242), [Proc. Amer. Math. Soc. 149 (2021), 3417–3424](https://doi.org/10.1090/proc/15510).
  - Theorem 2.7: a point-finite covering of the separable infinite-dimensional Hilbert space by closed or open balls has $`2^{\aleph_0}`$ members. So $`\ell_2(\Gamma)`$ has no point-finite covering by balls of positive radius if $`|\Gamma|\lt2^{\aleph_0}`$, and no infinite-dimensional Hilbert space has one by open balls.
  - Theorem 3.7: the same for Banach spaces that are uniformly rotund and uniformly smooth.
  - Theorem 2.5: countably many slices of the unit ball that miss the origin and cover the unit sphere of an infinite-dimensional reflexive space are not point-finite. Lemma 2 of our proof refines this theorem, and we give a full proof of the lemma.
- V. P. Fonf and C. Zanco, *Covering the unit sphere of certain Banach spaces by sequences of slices and balls*, Canad. Math. Bull. 57 (2014), 42–50: the separable Hilbert space.
- V. P. Fonf, M. Levin and C. Zanco, [*Covering $`L^p`$ spaces by balls*](https://arxiv.org/abs/1212.2817), J. Geom. Anal. 24 (2014), 1891–1897: separable spaces that are uniformly rotund and uniformly smooth.
- J. Lindenstrauss and R. R. Phelps, *Extreme point properties of convex bodies in reflexive Banach spaces*, Israel J. Math. 6 (1968), 39–48: the source of the weak Baire argument.

The proof uses none of these theorems.

## Prior-art search, 27 December 2026

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues, pull requests, `main` and `research`, by arXiv number and terms | no earlier work |
| arXiv | point-finite coverings, coverings by balls, Klee, newest first | nothing after the 2021 note on this question |
| Semantic Scholar | papers citing Klee 1981 and De Bernardi 2021 | no solution. The 2026 papers among them do not treat it |
| Full texts of [`2604.15092`](https://arxiv.org/abs/2604.15092), [`2609.35180`](https://arxiv.org/abs/2609.35180), [`2602.12934`](https://arxiv.org/abs/2602.12934), [`2609.29279`](https://arxiv.org/abs/2609.29279) | point-finite | no statement about this question |
| Crossref, DataCite, Zenodo, OpenAlex | point-finite, covering, balls, Hilbert, Klee | no solution |
| GitHub | issues and [`10m-u/open-problems-catalog`](https://github.com/10m-u/open-problems-catalog) | the catalogue lists the problem as Q1848, open, last checked on 6 October 2026 |
| Hexagon, Palomar, OpenAI manuscript index, Left to Solve, Principia Math, Sun Prize submissions, `formal-conjectures` | terms | no match |
| MathOverflow and web search | statement of the problem and of the theorem | no solution found |

Limits: Klee's 1986 paper was not opened. GitHub code search was unavailable because of a rate limit.
