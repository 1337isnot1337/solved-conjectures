# Sources

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## The questions

- M. Lassak and S. J. Szarek, *Banach–Mazur distance and related methods of comparing convex bodies*, November 2026, [arXiv:2611.21947](https://arxiv.org/pdf/2611.21947v1.pdf#page=33). Definition 5 is on page 29, Theorem 15 on page 30, Theorem 18 on page 32, Problems 14 and 15 and the definition of $`\xi_M`$ on page 33.
  - Problem 15: "Is it true that $`\xi_M=3`$ for every $`M\in\mathcal M^3`$?" The survey says that this is "stated as a conjecture on p. 375 in [162]".
  - Problem 14: "Given $`n\ge3`$, find $`\max\{d^{\mathrm{ctr}}_{BM}(C,M):C\in\mathcal C^n,M\in\mathcal M^n\}`$. At the very least, prove an upper estimate better than $`2n-1`$ or a lower estimate better than $`n`$."
- M. Lassak, *Approximation of plane convex bodies by centrally symmetric bodies*, J. London Math. Soc. (2) 40 (1989), 369–377. This is [162] in the survey. We did not have access to the paper.

## Used results

- The bound $`d^{\mathrm{ctr}}(C,M)\le2n-1`$ is due to Lassak (Theorem 15 of the survey). Lemma 11 contains a proof. The decomposition in Lemma 10 is known from work of Giannopoulos, Perissinaki and Tsolomitis, of Bastero and Romance, and of Gordon, Litvak, Meyer and Pajor, which the survey cites on page 31. We include a proof.
- The fact that a sum of fourth powers of four linear forms in general position determines the forms is classical (apolarity). We include a proof.

## Search for earlier answers

On 27 December 2026 we searched arXiv, DataCite and Zenodo, Hexagon, the web, the issues and both branches of this repository, and a catalogue of public collections of AI results. Search terms were combinations of Banach–Mazur, Lassak, Szarek, simplex, tetrahedron, symmetric body, homothetic, capability and the number of the survey. We found several answers to other problems of the survey, among them:

- [Zenodo 24968252](https://doi.org/10.5281/zenodo.24968252) (8 December 2026) on Problem 8 for $`n=3`$. It concerns the distance of a simplex from a body that is not symmetric, without a common centre.
- [Zenodo 24572739](https://doi.org/10.5281/zenodo.24572739) and [Zixuan He’s Theorem 1](https://worldresearchstate.com/research/papers/WRS-P007217/v/1/paper.pdf#page=1) on the common-centroid distance of a triangle and a pentagon. The polygon problem is Problem 17. Problems 14 and 15 here concern centrally symmetric bodies.
- [Zenodo 25515239](https://doi.org/10.5281/zenodo.25515239) on homothetic rectangular boxes.

We found no treatment of Problems 14 and 15.
