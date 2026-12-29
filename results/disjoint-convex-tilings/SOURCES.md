# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Where the question comes from

- C. A. De Bernardi, T. Russo and J. Somaglia, *Lattice tilings of Hilbert spaces*, [`arXiv:2505.04267v1`](https://arxiv.org/abs/2505.04267), [Trans. Amer. Math. Soc.](https://doi.org/10.1090/tran/9826) (2026).
  - [Problem 6.2, p. 23](https://arxiv.org/pdf/2505.04267v1.pdf#page=23): "Does there exists a disjoint tiling by bounded convex bodies in $`\ell_2(\mathfrak c)`$?" The authors write that it "remains open whether a disjoint tiling of a Hilbert space might be possible at all" and that they "repeat (and rephrase)" Question 3.4 of Klee.
  - Theorem A: for $`\Gamma^\omega=\Gamma`$ the space $`\ell_2(\Gamma)`$ has a lattice tiling by translates of a bounded symmetric convex body. Theorem 3.9 shows for this tiling that the regular points are dense in the boundary of each tile. Our Theorem 1 gives dense regular points in the union of the boundaries for every convex tiling.
- V. Klee, [*Dispersed Chebyshev sets and coverings by balls*](https://doi.org/10.1007/BF01458288), Math. Ann. 257 (1981), 251–260. There is a [free scan](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0257/LOG_0043.pdf). A *simple* covering is a covering by pairwise disjoint sets.
  - Question 3.4, p. 258: "Which topological vector spaces admit simple coverings by closed convex proper subsets with nonempty interiors? Does every normed linear space of density character $`\ge2^{\aleph_0}`$ admit such a covering?" Corollary 3 answers the second question in the negative and gives a partial answer to the first.
  - Proposition 3.3, p. 258: a topological vector space with such a covering has density at least $`2^{\aleph_0}`$.
  - Remark 3.7, p. 259: "There is no discrete Chebyshev set in a uniformly rotund Banach space." The proof uses Vlasov's theorem that locally compact Chebyshev sets in such spaces are suns. This contains our Corollary 5.
  - Theorem 3.8, p. 259: a uniformly rotund or uniformly smooth normed space has no simple covering by balls. The proof is omitted there.

## Earlier results

- C. A. De Bernardi and L. Veselý, [*Tilings of normed spaces*](https://doi.org/10.4153/CJM-2015-057-3), Canad. J. Math. 69 (2017), 321–337.
  - [Theorem 3.8(i) and (iii)](https://air.unimi.it/retrieve/dfa8b99a-18d6-748b-e053-3a05fe0a3a96/Tilings%20Vesely%20DeBe_official_preprint.pdf#page=8) shows that a disjoint tiling of a locally convex space must be uncountable. The same holds for a tiling without common flat points if the space is completely metrizable.
  - Theorem 4.2 and Corollary 4.3: no disjoint tiling of a normed space, and no tiling without common flat points of a Banach space, consists of Fréchet smooth bodies.
  - Lemma 3.7: at a regular point that lies in exactly two tiles, both tiles are flat. Corollary 2 uses a similar argument.
  - Section 5: a disjoint tiling of some $`\ell_1(\Gamma)`$ by bounded locally uniformly rotund bodies.
- V. Klee, E. Maluta and C. Zanco, [*Tiling with smooth and rotund tiles*](https://matwbn.icm.edu.pl/ksiazki/fm/fm126/fm126120.pdf), Fund. Math. 126 (1986). [Corollary 1.2, p. 271](https://matwbn.icm.edu.pl/ksiazki/fm/fm126/fm126120.pdf#page=2) rules out countable rotund tilings in dimension at least two. In a separable normed space disjoint nonempty interiors force countability. [Theorem 1.5, p. 273](https://matwbn.icm.edu.pl/ksiazki/fm/fm126/fm126120.pdf#page=3) describes the interiors in a countable convex tiling of a Banach space. Take all pairwise tile intersections whose affine hull is dense in a closed hyperplane and remove the closure of their union. The connected components that remain are exactly the tile interiors. Here Corollaries 3 and 4 also apply to uncountable tilings in weakly compactly generated spaces.
- V. Klee and C. Tricot, [*Locally countable plump tilings are flat*](https://doi.org/10.1007/BF01457365), Math. Ann. 277 (1987): tilings of a Banach space by smooth or rotund bounded bodies are uncountable. We quote it from De Bernardi and Veselý.
- V. Klee, E. Maluta and C. Zanco, *Uniform properties of collections of convex bodies*, Math. Ann. 291 (1991), [p. 174](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0291/LOG_0017.pdf#page=23): "Certain nonseparable $`\ell^1`$-spaces admit disjoint tilings by translates of the unit ball. It is not known whether any other Banach spaces admit disjoint bounded convex tilings." Corollary 3 excludes all weakly compactly generated spaces. The same page says that it was not known whether any normed space admits a convex tiling in which each tile is rotund. This is the background of Corollary 4.
- V. P. Fonf, A. Pezzotta and C. Zanco, [*Singular points for tilings of normed spaces*](https://doi.org/10.1216/rmjm/1021477249), Rocky Mountain J. Math. 30 (2000), 857–868. Its abstract is about the existence of singular points.
- P. Koszmider and P. Szewczak, *On disjoint tilings of $`\ell_1(\kappa)`$ by star-shaped bodies*, [`arXiv:2609.35180`](https://arxiv.org/abs/2609.35180). It calls Klee's examples "still the only known source of discrete Chebyshev sets in normed spaces".

For separable spaces Theorem 1 follows from Baire's theorem, because there are only countably many tiles. The new part is the nonseparable case.

## Tools used in the proof

- W. J. Davis, T. Figiel, W. B. Johnson and A. Pełczyński, [*Factoring weakly compact operators*](https://doi.org/10.1016/0022-1236(74)90044-5), J. Funct. Anal. 17 (1974), 311–327: a weakly compact set lies in the image of the unit ball of a reflexive space under a bounded operator.
- E. Asplund, [*Fréchet differentiability of convex functions*](https://doi.org/10.1007/BF02391908), Acta Math. 121 (1968), 31–47: continuous convex functions on reflexive spaces are Fréchet differentiable on a dense set.

## Prior-art search, 27 December 2026

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues, pull requests, `main` and `research`, by arXiv number and terms | no earlier work on this problem |
| arXiv | disjoint tilings, tilings in functional analysis, newest first | only the papers above |
| Semantic Scholar | papers citing `2505.04267` and De Bernardi–Veselý 2017 | no solution |
| Full texts of [`2604.15092`](https://arxiv.org/abs/2604.15092), [`2609.35180`](https://arxiv.org/abs/2609.35180), [`2002.04308`](https://arxiv.org/abs/2002.04308), [`2001.04372`](https://arxiv.org/abs/2001.04372) | disjoint tilings | no statement about Hilbert or reflexive spaces of density at least $`\mathfrak c`$ |
| Crossref, DataCite, Zenodo, OpenAlex | tilings, Chebyshev sets, Hilbert, Banach, Klee | no solution |
| GitHub issues and [`10m-u/open-problems-catalog`](https://github.com/10m-u/open-problems-catalog) | tilings | the catalogue lists the problem as Q1847, open, last checked on 6 October 2026 |
| Hexagon, Palomar, OpenAI manuscript index, Left to Solve, Principia Math, Sun Prize submissions, `formal-conjectures` | tiling, Chebyshev, Klee, Banach, rotund | no match |
| MathOverflow and web search | statement of the problem and of the theorem | no solution found |

The original readers lacked the 1986 and 2000 papers. On 29 December we checked the 1986 scan linked above. For the 2000 paper we could verify only the [abstract](https://www.bgu.ac.il/en/researcher/vladimir-fonf/publications/316303515/). For nonseparable spaces we found no earlier statement of Corollary 4. GitHub code search was unavailable because of a rate limit.
