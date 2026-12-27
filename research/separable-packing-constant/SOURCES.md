# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Primary source

C. A. De Bernardi, T. Russo, Ş. Sezgek and J. Somaglia, *Packings in classical Banach spaces*, [`arXiv:2602.12934v2`](https://arxiv.org/abs/2602.12934) (2026).

- [Problem 7.5, p. 38](https://arxiv.org/pdf/2602.12934v2.pdf#page=38): "Is there a separable normed space $`X`$ such that $`\gamma(X)=2`$? What about a (separable) super-reflexive one?" We answer both parts, and the second for every density.
- [Problem 7.3, p. 38](https://arxiv.org/pdf/2602.12934v2.pdf#page=38): "Is it true that $`\gamma^*(C(K))=1`$ for all (metrisable) compact topological spaces?" We answer the metrisable case. The paper proves it for zero-dimensional $`K`$ ([Theorem 4.4, p. 17](https://arxiv.org/pdf/2602.12934v2.pdf#page=17)) and shows $`\gamma^*(X)=1`$ for separable octahedral $`X`$, which includes $`C([0,1])`$.
- The paper's section on uniformly convex spaces proves $`\gamma^*(X)\le2/(1+\varphi_X(1))`$, where $`\varphi_X`$ is the tangential modulus of convexity of the given norm ([Theorem 6.6, p. 31](https://arxiv.org/pdf/2602.12934v2.pdf#page=31)). So $`\gamma(X)\lt2`$ was known when the norm itself is uniformly convex. The bound is trivial when $`\varphi_X(1)=0`$, which happens for some super-reflexive norms. Our Theorem 2 covers all of them.
- [Fact 5.15, p. 26](https://arxiv.org/pdf/2602.12934v2.pdf#page=26): finite-dimensional spaces satisfy $`\gamma(X)\lt2`$. We use this fact.

## Results used and credited

- P. Enflo, *Banach spaces which can be given an equivalent uniformly convex norm*, Israel J. Math. 13 (1972), 281–288.
- C. St. J. A. Nash-Williams, *On well-quasi-ordering transfinite sequences*, Proc. Cambridge Philos. Soc. 61 (1965), 33–39.
- C. Bessaga and A. Pełczyński, *On bases and unconditional convergence of series in Banach spaces*, Studia Math. 17 (1958), 151–164.
- R. C. James, *Uniformly non-square Banach spaces*, Ann. of Math. 80 (1964), 542–550, for almost isometric copies of $`c_0`$.
- K. J. Swanepoel, *Simultaneous packing and covering in sequence spaces*, Discrete Comput. Geom. 42 (2009), 335–340 ([`arXiv:0806.4473`](https://arxiv.org/abs/0806.4473)), for $`\gamma(\ell_p)=2^{1-1/p}`$. Used only in a remark.
- S. J. Dilworth, E. Odell, Th. Schlumprecht and A. Zsák, *Coefficient quantization in Banach spaces*, [`arXiv:math/0606317`](https://arxiv.org/abs/math/0606317). [Theorem 3.2](https://arxiv.org/pdf/math/0606317v1.pdf#page=11) contains the case $`K=[0,1]`$ of Proposition 6.1, with the Schauder basis.
- C. A. De Bernardi, T. Russo and J. Somaglia, *Lattice tilings of Hilbert spaces*, [`arXiv:2505.04267`](https://arxiv.org/abs/2505.04267), for $`\gamma^*(X)\le2`$ in every infinite-dimensional normed space. Context only.

The use of trees of countable rank to find $`c_0`$ follows Bourgain's method of ordinal indices. The statement about sequences in Section 4 of the proof is related to the Elton–Odell theorem on separated sequences in the unit ball, but we do not use that theorem.

## Prior-art search, 27 December 2026

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues, pull requests, `main` and `research`, by arXiv number and terms | no earlier work |
| arXiv | authors of the source, "simultaneous packing", "Kottman" | no later paper on this problem |
| Semantic Scholar | papers citing the source | one paper, [`arXiv:2604.15092`](https://arxiv.org/abs/2604.15092), on tilings and coverings of $`\ell_1`$ |
| DataCite, Zenodo, Crossref | packing, covering, Banach space, Kottman constant | no match beyond the source |
| GitHub code, repositories and issues | arXiv number, title, terms | [`10m-u/open-problems-catalog`](https://github.com/10m-u/open-problems-catalog) lists the separable question as Q1845 and the $`C(K)`$ question as Q1843, both open when checked there on 6 October 2026 |
| Omega tracker | terms and arXiv number | no match |
| Authors' talks | [Russo's 2026 slides, Zaragoza](https://banach26.unizar.es/slides/russo.pdf) | both parts of Problem 7.5 listed as open |
| Web search | statement of the problem and of the theorem | no solution found |
| Second search by another session | authors, problem numbers, exact constants, arXiv, DataCite, public repositories, Hexagon, Palomar | no earlier solution. It found the Dilworth–Odell–Schlumprecht–Zsák overlap credited above |
