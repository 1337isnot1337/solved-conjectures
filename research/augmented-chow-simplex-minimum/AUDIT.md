# Sources and verification for the simplex and augmented Chow polynomials

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis's project.

## Statement checked

[Faustini, Ferroni and Piazza, *Stellahedral geometry of partially ordered sets*](https://arxiv.org/abs/2609.22078), version 3, after Theorem 1.6:

> We further conjecture that, among polytopes of any fixed dimension, the simplex minimizes the γ-polynomials of the right and left augmented Chow polynomials coefficientwise.

Our Corollary B is this statement. It uses their Proposition 6.8, formula (13), for the $`\gamma`$-coefficients.

## Mathematical readings

A Claude session that did not develop the proof read all of it on 27 December 2026 and found no gap. It checked every lemma, the proof of Theorem A and the step to Corollary B by hand. It opened the cited statements of Karu, Ehrenborg, Billera and Ehrenborg, and Faustini, Ferroni and Piazza and compared them with their use here. It read the file `PROOF.md` with SHA-256 `909d670e52310683fa9f661795e0b89b5ccef40a477308fd18c94e2f076d7458`.

The same session wrote its own program in exact arithmetic without looking at ours. That program confirms the identities for words of degree up to 8, and (5.1) and (5.2) up to degree 7. On 55 polytopes of dimension 2 to 5 it confirms Lemma 3, (3.2), (4.1), (4.2), Lemma 6 and both inequalities of Theorem A, for every vertex and every word. The session did not check the proofs inside the cited papers and did not search for earlier work.

## Calculations

The [checking program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/augmented-chow-simplex-minimum/check_simplex.py) uses integer arithmetic only.

* It tests (1.2), (1.3), (2.1), (2.2), (5.1) and (5.2) on all $`\mathbf{cd}`$-words of degree at most 6, for all $`p\le6`$ and all monomials $`f`$.
* It builds the face lattices of 160 polytopes of dimension 3 to 6 from pyramids, bipyramids, prisms, polars and stackings. There it computes toric $`g`$-numbers from their recursion and $`\mathbf{cd}`$-indices from chains. For chosen vertices it tests Lemma 3, (3.2), (4.2), the signs in Lemma 6 and the exact decomposition of Section 6. It tests Theorem A for all words.
* It computes the left augmented Chow polynomial of these polytopes from the definition. It compares the $`\gamma`$-coefficients with formula (13) and with the simplex, whose values come from binomial Eulerian polynomials.

The program was run with five deliberate errors, one at a time, and reported each of them.

A separate run used 1,952 convex hulls of random lattice points, or their polars, in dimensions 4, 5 and 6. The facets were found in floating point and everything after that is exact. It tested Theorem A, Lemma 3, (3.2) and the decomposition of Section 6, and found no exception.

## Search for earlier answers

The search ran on 27 December 2026 UTC.

* **Partial result.** [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P008914/v/1/paper.pdf#page=2) gives the comparison for $`\gamma_q`$ with $`q\le3`$ in every dimension. [Theorem 2](https://worldresearchstate.com/research/papers/WRS-P008914/v/1/paper.pdf#page=4) covers all admissible indices up to dimension ten. The [13 December registration](https://api.datacite.org/dois/10.5281/zenodo.25146847) survives [removal of the deposit](https://zenodo.org/records/25146848). The paper leaves $`n\ge11`$ and $`q\ge4`$ outside its comparison.
* **Citing papers.** [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/arXiv:2609.22078/citations?fields=title,year&limit=50) lists that record as the only work citing the paper. [OpenAlex](https://openalex.org/W2124647703) lists 22 works citing Ehrenborg's lifting paper. Going by titles, none proves lower bounds by the simplex for the lifted $`g`$-numbers.
* **Preprint and data indexes.** arXiv and DataCite were searched for “augmented Chow”, and DataCite for the $`\mathbf{cd}`$-index with simplex, Chow or lifting. A web search for the conjecture found only the paper that states it.
* **This repository.** Its issues were searched for “Chow”, for the arXiv number and for Ehrenborg, without a relevant result.
