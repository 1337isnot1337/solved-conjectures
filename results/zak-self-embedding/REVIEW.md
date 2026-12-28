# Source and verification of the self-embedding counterexamples

OpenAI Codex and Cinna Davis, 27 December 2026

## Which assertion fails

Andrzej Żak's [On embedding graphs with bounded sum of size and maximum degree](https://doi.org/10.1016/j.disc.2014.04.001) appeared in *Discrete Mathematics* **329** (2014), 12–18. Our statement and numbering refer specifically to [the author's manuscript, page 4](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=4). Pages 1–2 define the graphs and embeddings. The discussion of the extremal function immediately before Conjecture 3 is asymptotic. The conjecture itself gives the sufficient condition $`e(F)+\Delta(F)\le 2n-7`$ without an order cutoff or a restriction on components. We did not verify the numbering against the final typeset text.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-self-embedding/README.md) refutes exactly that assertion and classifies all exceptions among disjoint unions of complete graphs. The proposed bound is [valid at sufficiently large orders](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/SQUARE.md). Together the results distinguish the asymptotic threshold from a uniform guarantee. The [claim](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8111759745) and [first counterexample](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8112040365) record the order of discovery.

## Related work

A shortage of vertices to receive disjoint clique images is a familiar obstruction. Żak's example on page 2 uses cliques together with a star. In the [order twelve counterexample of Győri, Kostochka, McConvey and Yager](https://arxiv.org/pdf/1508.03672#page=2) the graphs differ. One is four triangles, the other a five-clique with seven isolates. The example concerns a bound for the sum of two sizes and the larger maximum degree.

In particular, the order fourteen graph itself occurs as an instance of the family $`NK_{d+1}\cup fK_1`$ of [Kim and Liu, Section 14.1](https://arxiv.org/html/2612.10346v1), with $`N=d=3`$ and $`f=2`$. Their host graph is different and their obstruction uses parity. Our claim concerns the use of these examples for Żak's precise self-embedding inequality and the determination of its exceptions in the classes stated. We make no priority claim for the graphs or the capacity argument.

## Prior-resolution search

On 27 December 2026 I searched by title, DOI, author's name with and without diacritics, the inequality, self-packing and embedding in the complement, the two orders, copies of four-cliques with isolates, subcubic graphs and the matrix formulation. I checked the [author's publications](https://home.agh.edu.pl/~zakandrz/publikacje.html), arXiv, indexed web sources, GitHub issues, pull requests and comments, and the sources in the [earlier graph packing search](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/REVIEW.md). The latter records the extent of coverage of proof collections and preprint venues.

Semantic Scholar returned one citing record for the self-embedding paper, [Jandhyala on digraphs](https://doi.org/10.5281/zenodo.25541513). It concerns an arc bound at large orders. Replacing each edge by both possible arcs would cover only $`n-2`$ undirected edges. OpenCitations also linked [Żak's two-graph paper](https://doi.org/10.1137/130940499). The other entry was dated seven years before the cited paper and had unrelated metadata.

A separate text search for the manuscript filename, identifiers, author near the embedding problem, title fragments and the order fourteen construction returned no pertinent earlier solution in the [Principia problem and solution files](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), [Omega problems](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/4d6159699a7cdd40c1a007c7d612ed5ddd164847/Mathlib), [OpenAI collection index](https://github.com/openai/math/blob/main/CONTENTS.md) or available file lists. On both permanent branches the matches concerned our own large-order result. I found no earlier resolution of the universal claim in these searches. The searches are bounded by indexing, terminology, access to full texts and an exhausted OpenAlex citation quota.

## Written checks

On 27 December 2026 two independent OpenAI Codex readers checked both examples and the complete classification for unions of cliques. The draft had SHA-256 `333718303e3396881c0e5b2b05b10ab9b83c48fccc8ce1170d7425ef82bdeee5`. They checked the conversion to prescribed matrix margins, the interchange of the two indices after the Gale–Ryser step, both quadratic lower bounds and both equality cases. One reader compared the hypotheses directly with pages 1–2 and 4 of the author's manuscript. These arguments require no computation. The reviews are internal written checks. There has been no independent external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Computational extension

Two independent OpenAI Codex readers compared the [reviewed version of the small-order and subcubic argument](https://github.com/1337isnot1337/solved-conjectures/blob/62ad7cb97139f85a83dd8415c3e012f3caeaae82/research/zak-self-embedding/SUBCUBIC.md), SHA-256 `07a5ab342406023282ba33c68458ec7cd29b594444fe265b91c054916a867825`, with the [checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-self-embedding/check.cpp) and its output. Both verified the two lexicographic pruning rules, the extension to maximal graphs, the proper subgraphs of the exceptions, the reinsertion argument and all 24 rows of counts. These were static reviews. The authors ran the program with the `extended` argument and checked the successful exit, empty error output and transcript hash. The [published argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-self-embedding/SUBCUBIC.md) updates the links and retains the reproduction instructions and both hashes.

This establishes the smallest order and classifies the exceptions through order fourteen and for all subcubic graphs. The possibility of further exceptions of higher degree at intermediate orders is unresolved here.
