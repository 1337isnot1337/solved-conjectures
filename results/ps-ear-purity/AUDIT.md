# Sources and verification for the PS-ear counterexample

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. OpenAI Codex obtained the constructions, proofs and code for Cinna Davis’s project.

## Statement checked

The target is [Steven Klee and Brian Nugent, Conjecture 10, page 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=6), [Electronic Journal of Combinatorics 27(3), P3.17 (2020)](https://doi.org/10.37236/8389). It asks whether the h-vector of any PS ear-decomposable simplicial complex is a pure O-sequence. See the [definitions on page 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=3), also [Definitions 1.1 and 1.2](https://arxiv.org/pdf/1811.04059v1#page=2) and [Conjecture 1.10](https://arxiv.org/pdf/1811.04059v1#page=5) in the preprint. A ball must meet the earlier union exactly in its boundary. The conjecture has no dimension restriction.

[Imani, Johnson, Keeling-Garcia, Klee and Pinckney, page 743 (2014)](https://msp.org/involve/2014/7-6/involve-v7-n6-p03-s.pdf#page=2) stated this general proposal and proved the graph case. Klee and Nugent proved dimension two. The 2014 paper cites Chari’s Conjecture 3. In the [available scan, page 17](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/ChariManoj/Chari2.pdf#page=17), [Chari](https://doi.org/10.1090/S0002-9947-97-01921-1) asks for a shellable pure monomial order ideal for each coloop-free matroid. That assertion is distinct. Chari’s PS decomposition theorem for such matroids motivates asking if just a PS decomposition suffices.

The counterexamples in every dimension at least five disprove the general PS assertion. They violate circuit elimination. This leaves [Stanley’s matroid conjecture](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) and Chari’s matroid assertion open. The lower bounds on dimension and vertex count apply specifically with two balls after the initial sphere. The proof that at least two balls are necessary applies without a size restriction.

## Independent mathematical readings

* Two independent Codex readers examined the ten-vertex proof at Git blob `90af44098cf89abd93dea35d4c9b5e8201711c49` against the source definitions and conjecture. They checked all ranks, both boundary identifications, the circuit-elimination failure, the initial and final coefficients including the dimension-five endpoint, and the support cases. Both specifically checked the equality case of the two-deletion bound and the potential overlap with an adjacent pure power in the last step. They found no gap.
* An independent reader checked the simultaneous construction for boundaries in the initial sphere at blob `70c2a7f4c2779d3e593a9d38b3870818cf3cb1f4`. The review covered singleton conventions, matching boundary blocks, disjoint additions of boxes and their common top degree.
* A further reader checked the reduction at blob `0885e68ef84da2a9e08bad5044c0153f55a1b292` and certificate verifier at `c4c3d947208ff4c8a4f1844659765259a9ce6911`. The review covered the padded partitions, both core cases, sorted capacities, the small ranges, and the loops producing polynomials and taking unions of divisors. It found no gap in the argument or implementation. This reader did not execute the program or establish the counts independently. The execution is recorded below.

The reviews were internal. They concern mathematical validity and do not establish publication priority. There is no Lean proof or external refereeing.

## Reproducible calculations

Use Python 3.10 or later in the directory containing the programs and witness data. Both programs use only the standard library and run with assertions disabled.

```sh
python3 -I -B -O check_ps_five.py
python3 -I -B -O check_ps_thresholds.py
```

The first program, Git blob `a2167272dc1d390c1db973157694a744f1b4179e`, rebuilt the faces by testing all subsets on ten through fourteen vertices. In dimension five the counts by size, including the empty face, were $`(1,10,44,107,152,121,44)`$. The h-vector was $`(1,4,9,11,10,6,3)`$. The checker formed all 84 sextics on four variables and their divisors. Of 95,284 triples of distinct sextics, the counts left after comparing degrees 1, 5, 4, 2 and 3 in order were 82,390, 7,388, 252, 60 and zero. The proof of nonpurity in every dimension at least five is independent of this calculation.

The second program is part of the proof of the two size thresholds. It generated 1, 3, 10, 34, 122, 49 and 6 distinct profiles in degrees one to seven respectively, counted all divisors of the explicit triples in `ps-two-ball-witnesses.txt` (Git blob `dbd312628bb370a2eab2448cb8f0bc59026359e2`), and matched every profile exactly once. The entries through degree five handle all vertex counts. The remaining degrees cover at most nine vertices. The certificates were found by searching triples up to permutations of variables, with preliminary filtering by inclusion-exclusion. The verifier directly enumerates monomials and needs neither a completeness assumption on that search nor any numerical fingerprint.

## Search for earlier resolutions

The [original account](https://github.com/1337isnot1337/solved-conjectures/issues/336#issuecomment-8109862543), [first audit](https://github.com/1337isnot1337/solved-conjectures/blob/02f27c6d5df899452baf371a6df9e5b41bf10178/research/stanley-pure-o-sequence/ps-audit.md) and [second audit](https://github.com/1337isnot1337/solved-conjectures/blob/1df546c09229338be37544baf8ae05fcd65ed22f/research/stanley-pure-o-sequence/ps-small-audit.md) record the earlier constructions, queries, reviews and source versions. The first obstruction used the signed count for boxes also present in [Alan Daitch’s prior work](https://github.com/alandaitch/stanley-corank3/blob/7180bc70d8f8d7de1ad67f078a8c2a49a1362b8e/avances-2026-12-07/dos-pesos-mixtos/ISOMETRIA_MASAS.md). We make no priority claim for that method. The ten-vertex proof uses elementary support and divisor counts instead.

* I checked the exact conjecture, alternative numbers, authors, DOI, PS terminology, the displayed h-vector, and variants involving joins of simplex boundaries, pure monomial order ideals and matroid h-vectors. [MathDB](https://mathdb.com/p/nb17a7edd115/pure-o-sequence-conjecture-for-ps-ear-decomposable-simplicia) listed no solution in the search. Its status can lag, so this alone carries little weight.
* The earlier audit covers primary papers, DataCite, Hexagon, indexed paper repositories, forums and personal repositories. It includes Principia, the Omega problem files, Mathlib, formal conjectures and Open Math Agents. I checked the titles and available metadata of 79 [papers citing Chari](https://api.semanticscholar.org/graph/v1/paper/44b00ee4d71f962c941b088943bac317d9533dc4/citations?fields=title,abstract,externalIds,publicationDate&limit=500). The [type-two unimodality theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/90fc73b245b69b2faff08456727df63197d698ae/results/algebra-and-coding/r229-pure-o-type-two/PROOF.md) concerns the shape of sequences already known to be pure. Here three maximal monomials would be needed and the question is whether a pure realization exists at all.
* [Crossref](https://api.crossref.org/works/10.37236/8389), [OpenAIRE](https://api.openaire.eu/search/publications?doi=10.37236%2F8389&format=json), [OpenCitations by DOI](https://api.opencitations.net/index/v2/citations/doi:10.37236/8389) and [by record number](https://api.opencitations.net/index/v2/citations/omid:br/06903913347), and [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/8389/citations?fields=title,abstract,publicationDate,externalIds&limit=1000) returned no citations of the source article in these lookups. [OpenAlex](https://openalex.org/W2899687882) reported one citing work. The citation-list request hit the daily quota, so that work remains unidentified. Direct access to Conjectures.io timed out. These are limits of the search.
* I refreshed searches on main at `b194e34aebbaa0fd445f04feef8d94b0bff57df6` and research at `2fc915666c04cab84e785274745507487bfc4cc7` and checked open and closed issues and PRs. The [Stanley campaign](https://github.com/1337isnot1337/solved-conjectures/issues/336) contains our earlier versions. The [separate tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3097) concerns the unrestricted PS question.

This bounded search on 27 December 2026 UTC found no earlier resolution of the precise PS assertion.
