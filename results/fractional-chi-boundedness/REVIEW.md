# Review and sources for fractional chromatic number and χ-boundedness

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3438)

## Exact target

[Problem 16 of the 2026 Barbados Graph Theory Workshop list](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf), "χ-boundedness and polynomial χ∗-boundedness", from Tung Nguyen. It asks two questions. In both, χ⋆ is the fractional chromatic number.

> Let G be a χ-bounded hereditary class of graphs such that there exists d ≥ 1 for which every graph G ∈ G has fractional chromatic number at most ω(G)^d. Is G polynomially χ-bounded?

> Let G be a (polynomially) χ⋆-bounded hereditary class of graphs such that all triangle-free graphs in G have bounded chromatic number. Is G (polynomially) χ-bounded?

Corollary 2 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-chi-boundedness/PROOF.md) answers the first question and Corollary 3 the second, in the plain and in the polynomial version. All answers are no.

## Proof review

Claude wrote the proof. An OpenAI Codex session and a second Claude session that did not take part in developing it read Theorem 1, Lemmas 1 to 6 and Corollaries 2 and 3 in full on 27 December 2026. Both read [research commit 005ba39f](https://github.com/1337isnot1337/solved-conjectures/blob/005ba39f366ba47b87b221d25c68ad2b4322386f/research/fractional-chi-boundedness/PROOF.md), Git blob `b97947ac7958af398f40f544566e9dfe7380b266`. Neither found a gap, and both compared the two questions with the printed list. They checked these points.

- The residues in Lemma 1, where it matters that $`p`$ is prime.
- The free action of $`\mathbb Z_p`$ and the dimension count before Dold's theorem in Lemma 2.
- Why a directed path with both ends in the random set has length divisible by $`p`$ (Lemma 4).
- Why directed paths stay unique after the gluing, and why the chromatic number stays large (Lemma 6).

The text here differs from that version in two places. The line with authors and date is new, and the proof of Lemma 2 writes "dist" with another TeX command so that GitHub renders it. The argument is unchanged. The readers did not check the remark on all χ-bounding functions in Section 5.

There is no external refereeing. A [Lean proof](FORMALIZATION.md) with a different construction was added later.

## Numerical tests

The proof does not depend on computation. The graphs in Theorem 1 are far too large to compute. A [small program](https://github.com/1337isnot1337/solved-conjectures/blob/005ba39f366ba47b87b221d25c68ad2b4322386f/research/fractional-chi-boundedness/small_tests.py) tested three lemmas on random examples and found no violation.

- Lemma 1 on 1,200 random digraphs with unique directed paths and 6 to 16 vertices, for $`p=2,3,5`$.
- Lemma 4 on 180,000 random directed paths, of which 7,432 had both ends in the random set.
- Uniqueness of directed paths in the construction of Lemma 6 for two small digraphs.

## Results used

- Dold's theorem on equivariant maps, the Hales–Jewett theorem and the theorem of de Bruijn and Erdős on finite subgraphs, as standard facts.
- Lemma 1 is due to [Briański, Davies and Walczak](https://arxiv.org/abs/2201.08814) (Lemmas 5 and 6). The proof is repeated.
- The remark on all χ-bounding functions uses their Lemmas 7 to 9.

## Earlier work

Searches on 27 December 2026 covered arXiv, DataCite, general web search, the papers that Semantic Scholar or OpenAlex list as citing [arXiv 2201.08814](https://arxiv.org/abs/2201.08814), [2201.08204](https://arxiv.org/abs/2201.08204) and [2203.03612](https://arxiv.org/abs/2203.03612), and both branches and the issues of this repository. The versions of the workshop list from March and July 2026 have no update on this problem. No answer to either question was found.

- [Briański, Davies and Walczak](https://arxiv.org/abs/2201.08814) separated polynomial χ-boundedness from χ-boundedness. They do not discuss the fractional chromatic number.
- [Carbonero, Hompe, Moore and Spirkl](https://arxiv.org/abs/2201.08204) found graphs without $`K_4`$ and with large chromatic number in which every triangle-free induced subgraph is 4-colorable. [Girão and coauthors](https://arxiv.org/abs/2203.03612) generalized this.
- [Chudnovsky, Cook, Davies and Oum](https://arxiv.org/abs/2310.11167) study classes whose χ-bounded subclasses are all polynomially χ-bounded.
- Orientations with unique directed paths are studied [here](https://arxiv.org/abs/2308.14010) and [here](https://arxiv.org/abs/2407.18346), without the fractional chromatic number.

A result that uses other words for the same questions could have been missed.
