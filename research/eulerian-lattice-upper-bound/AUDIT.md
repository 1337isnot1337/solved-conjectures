# Sources and verification for the upper bound conjecture on Eulerian lattices

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Hinman, *Face numbers of shellable CW balls and spheres*, Section 4](https://arxiv.org/pdf/2409.08427), published in the [Israel Journal of Mathematics](https://doi.org/10.1007/s11856-025-2887-y):

> Theorem 4.1 (Generalized Upper Bound Theorem). Let C(d, n) be the cyclic d-polytope on n vertices, and let P be a simplicial d-polytope with f_{d−1}(P) ≥ f_{d−1}(C(d, n)). Then f_k(P) ≥ f_k(C(d, n)) for k = 0, . . . , d−1.

> Conjecture 4.3 (Kalai). The Generalized Upper Bound Theorem applies to arbitrary Eulerian lattices.

Hinman says that this conjecture and the one for arbitrary polytopes remain open. He refers to G. Kalai, *The diameter of graphs of convex polytopes and f-vector theory*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4 (1991), 387–411. We did not have access to that article, so the statement is taken from Hinman's paper.

An Eulerian lattice is a finite graded lattice in which every interval with more than one element has as many elements of even rank as of odd rank. This is Stanley's definition. It does not ask for connected intervals, and the examples have lower intervals that are not connected.

## Mathematical readings

A Claude session that did not develop the proof read all of it on 27 December 2026 UTC, at [research commit 0f71c156](https://github.com/1337isnot1337/solved-conjectures/blob/0f71c1560cf8c851b2d1a169d41b808502d0b41b/research/eulerian-lattice-upper-bound/PROOF.md), SHA-256 `3551a38d27871b661e296c2922751585bc4f6bb3f9e48273c31e664596f84596`. It reported no gap. It checked the wording in Hinman's paper, every lemma, and Proposition 3 for each dimension up to four.

The same session wrote its own program and did not run ours. That program confirms the 16-vertex complex, its Euler characteristic 24 and the condition on all of its links. It builds the lattice of rank 6 and confirms its face numbers, the intersections of facets and the balance of the intervals above every nonempty cell. The session did not search for earlier work.

After that reading, one guard was added to our program. It now stops with an error under `python3 -O`, which would remove the checks. The checks themselves and the proof are unchanged.

## Calculations

The [checking program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/eulerian-lattice-upper-bound/check_lattice.py) proves the finite statement used in Section 3 of the proof. It then builds the lattice with 784 atoms explicitly. It checks that intersections of facets are elements, that the poset is graded and that all intervals have alternating sum zero. It rebuilds the surfaces of Section 4 for $`m=5,\dots,8`$, checks the counts of Lemma 5 for $`m<60`$, and evaluates explicit counterexamples for $`d=5,7,9,10,\dots,14`$.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **Citing papers.** [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/arXiv:2204.02568/citations?fields=title,year&limit=100) lists nine entries citing Hinman's earlier paper on Bárány's question. Going by titles, none treats this conjecture. For [the paper that states it](https://doi.org/10.1007/s11856-025-2887-y), both [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/arXiv:2409.08427/citations?fields=title,year&limit=50) and [OpenAlex](https://openalex.org/W7116711160) list no citing work.
* **Preprint and data indexes.** arXiv was searched for “Eulerian lattices” with “upper bound” and with “f-vector”, and for “generalized upper bound” with polytopes. Zenodo was searched for “Eulerian lattices”, “generalized upper bound” with polytopes and “face numbers” with polytopes. No record concerns the conjecture.
* **Public proof collections.** GitHub issues and pull requests were searched for the conjecture and for face numbers of polytopes, without a relevant result.
