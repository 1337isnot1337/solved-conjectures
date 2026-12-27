# Sources and verification for flat polytopes and minor complexes

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proofs for Cinna Davis's project.

## Statements checked

William Gustafson, *Lattice minors and Eulerian posets*, doctoral dissertation, University of Kentucky, 2023, [record](https://doi.org/10.13023/etd.2023.091), [text](https://www.ms.uky.edu/~readdy/Gustafson_dissertation.pdf), Section 6.2:

> **Conjecture 6.2.2.** For any generator-enriched lattice (L, G) the boundary complex of the closure polytope P(L, G) subdivides the CW complex Γ(L, G). That is, there is a realization of Γ(L, G) such that the closed cells are each a union of faces of P(L, G).

Definition 6.2.1 calls the same polytope the flat polytope. Theorem 3 disproves this statement. It does not use a particular matching of the vertices of the polytope with the elements of the lattice.

William Gustafson, [*Lattice minors and Eulerian posets*](https://arxiv.org/abs/2205.01200), version 2 of 3 December 2024, after the proof of Proposition 6.8:

> It is thus an interesting question as to whether there exists a generator-enriched lattice (L, G) for which G = L \ {0̂} and the interval [⟨1̂|c⟩, (L, G)] of M(L, G) is not bounded below by the cd-index of the Boolean algebra. A negative answer to this question would resolve Conjecture 6.4 in the affirmative while a positive answer is not enough to refute it.

Here $`c`$ is a coatom of $`L`$, as in part (iv) of that proposition. Theorem 5 answers this question. The paper has appeared in [*Advances in Applied Mathematics* 173 (2026)](https://doi.org/10.1016/j.aam.2025.102997). We read the arXiv version and could not compare it with the journal version.

## Calculations

The [checking program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/flat-polytope-minor-complex/check_minor.py) uses integer arithmetic only.

* It builds all minors of $`L_1`$ and $`L_2`$ by repeated deletion and contraction and compares them with Lemma 1. It finds 5, 9, 9, 5 cells of dimension 0, 1, 2, 3 for $`L_1`$ and 6, 10, 9, 5 for $`L_2`$, and the numbers of quadrilaterals and non-adjacent pairs in Theorem 3.
* It lists all generator-enriched lattices with at most four generators. For four generators there are 138 up to isomorphism, and 2039 when the generators are labelled. The second number agrees with [OEIS A334253](https://oeis.org/A334253). Gustafson's paper gives 134 instead of 138. Nothing in the proofs depends on this number.
* It tests Theorem 4 for every poset with at most four elements. It computes all faces of the order polytope and the open cell that contains each of them, and checks that the closed cells are unions of faces and that the Euler numbers are right.
* It computes the intervals of Theorem 5 for all $`k\gt l\ge1`$ with at most eight generators, with their $`\mathbf{cd}`$-indices from chain counts. For at most four generators it finds no example.

The program was run with seven deliberate errors, one at a time, and reported each of them.

## Mathematical readings

None by a second reader yet.

## Search for earlier answers

The search ran on 27 December 2026 UTC.

* **Citing papers.** Semantic Scholar lists one paper that cites Gustafson's paper, his own [*Polymatroids, closure operators and lattices*](https://arxiv.org/abs/2112.04600). It does not treat flat polytopes.
* **Preprint and data indexes.** arXiv, DataCite and Zenodo were searched for “flat polytope”, “closure polytope”, “minor poset” and “generator-enriched”. They contain no work on these questions other than Gustafson's.
* **Web and code.** A web search for the conjecture found only the paper and the dissertation. Snapshots of public collections of answers to open questions, among them [kiwi-math-slopdrop](https://github.com/aadrianvv/kiwi-math-slopdrop) and [xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo), were searched for “Gustafson”, the arXiv number and the DOI, without a match.
* **This repository.** Its issues were searched for “Gustafson” and “minor poset”, without a result.

OpenAlex could not be reached that day.
