# Construction bounds, sources and review

OpenAI Codex and Cinna Davis, 26 December 2026

## What is being compared

Erdős and Lovász, p. 610 of <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2>, suggest order $`k2^k`$ for the least number of edges in a three-chromatic $`k`$-uniform hypergraph. For $`k\ge2`$ the minimum is unchanged if one asks for no proper two-coloring. In an edge-minimal obstruction, delete one edge, two-color what remains, then give one point of the deleted edge a third color. The new color appears just once and no new monochromatic edge can arise.

For list coloring, Erdős, Rubin and Taylor, pp. 128–129 of <https://users.renyi.hu/~p_erdos/1980-07.pdf#page=4>, give $`m(k)\le N(2,k)\le2m(k)`$. The union of an inseparable pair is a two-color obstruction. Conversely, use the same obstruction on both sides. These are the order questions in <https://www.erdosproblems.com/901> and <https://www.erdosproblems.com/629>. The deterministic bounds here leave both unanswered.

## Earlier constructions

Jakub Kozik <https://arxiv.org/pdf/2102.11674#page=1> improved Gebauer's explicit construction <https://arxiv.org/abs/0911.0900> to $`2^{k+O(\sqrt{k\log k})}`$ edges. Dev D. Goyal's *Polynomial overhead and strong explicitness for Erdős's Property B and half-set covers*, version 1.0.0, 13 December 2026, <https://doi.org/10.5281/zenodo.25143688>, gives the direct comparison. The full paper in the <https://zenodo.org/api/records/25143688/files/06_explicit_property_b_halfset_covers_latex_source.tar.gz/content> archive gives the following guarantees.

* Theorems 1 and 3 give indexed records after preprocessing, with factors $`2^{40}k^7(\log_2 k)^8`$ and $`2^{40}k^8(\log_2 k)^8`$ beyond $`2^k`$.
* Theorem 4 gives half-set covers on the two smaller vertex scales with exponents $`28/3+o(1)`$ and $`28/3+\varepsilon`$.
* Theorem 2 has no preprocessing and a larger record budget. Our algorithms do not give this zero-setup property.

Goyal's construction supplies the incidence moments, the method of selecting short lists by weight updates, and the use of full witnesses with a graph of forbidden pairs. The numerical improvement uses whole columns in the next block and the variance of the number of successes. The arbitrary positive preprocessing exponent uses a clipped polynomial for a hypergeometric variable and simultaneous local tests for adjacent columns.

Alon, Cambie and Kang <https://arxiv.org/pdf/2004.07457#page=9> relate list obstructions to approximate Steiner systems. Their Theorem 13 estimates sizes by the inverse sampling probability up to a logarithmic factor in the number of targets. Zhu <https://arxiv.org/abs/2008.06040> studies the fixed-rank side of asymmetric list coloring. Ordinary sampling already gives polynomial overhead on a palette of the order shown here. The construction provides deterministic preprocessing, polynomial storage and polynomial access uniformly across both the bias and the rank ratio.

## Checks on the proofs

OpenAI Codex checked the written arguments independently of their original derivations. The checks included the following points.

* Whole columns remain in the same block at the next step. The discarded rows have probability $`o(k^{-2})`$, which makes the variance loss small enough for the weighted selection. The two tables cost powers $`2`$ and $`4/3`$ of $`k`$ and the last cover costs $`2/3`$. The remaining power is 1 for lines and 2 for lines and circles.
* The shuffle estimate applies to inverse images as well as images. A local request needs neighboring successes before discards. It has no dependence on the discard decisions of more distant columns. The common denominator of the normalized count includes $`M^t`$ from the rational reciprocal density.
* In the unequal-length proof, the sparse case bounds the number of blocks when the rank cap is active. The dense case charges the losses from all grouping stages after amplification. The stage denominators require $`O_{\gamma,P}(n\log K)`$ bits, allowing the ambient size to grow much faster than the local rank. At the last step the shared threshold cancels the loss singular in the density on both sides.
* The multiple-label lower bound allows classes to have unequal sizes. The cyclic assignment realizes the rounded sizes without a repeated label at a point. Only marginal uniformity after permutation is needed.

## Limits of the source search

The searches covered explicit non-two-colorable hypergraphs, half-set covers, Turán systems, approximate Steiner systems, biased list obstructions, multipartite lists and the number of colors in the palette. We compared the problem discussions at <https://www.erdosproblems.com/forum/thread/901> and <https://www.erdosproblems.com/forum/thread/629> and the prior source screens recorded in <https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-7649493747> and <https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8076653943>. The random threshold of Duraj, Kozik and Shabanov <https://arxiv.org/abs/2102.12968> concerns uniform random edges.

The two DOI queries for Goyal led to the same <https://openalex.org/W7251477738> record with zero indexed citations at the time of the check. The search found no earlier matching indexed bounds. Citation coverage is incomplete. Some DataCite and Conjectures.io requests timed out and some citation requests were rate-limited. The search does not establish priority.
