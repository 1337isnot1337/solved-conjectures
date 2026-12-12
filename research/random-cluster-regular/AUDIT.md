# Source, prior work and verification

**12 December 2026.** This package addresses the random-cluster growth prediction in [issue 1786](https://github.com/1337isnot1337/solved-conjectures/issues/1786). It arose while studying component sizes in the separate [Merino–Welsh campaign](https://github.com/1337isnot1337/solved-conjectures/issues/44#issuecomment-7649063600). The graph product conjecture is outside this result.

## Exact source

Ferenc Bencs, Márton Borbényi and Péter Csikvári, [Random Cluster Model on Regular Graphs](https://doi.org/10.1007/s00220-022-04552-1), Communications in Mathematical Physics **399** (2023), 203–248, published online 14 November 2022. The [journal PDF](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf) has SHA-256 `10d0adf8fa0d2831276ff78c82403e0c7fa94e3ec6c42243274ada871d64c297`. The [arXiv text](https://arxiv.org/pdf/2205.06565#page=36) has the same prediction.

* [Theorem 1.1, p. 205](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=3) treats $q\ge2$ and gives the angular polynomial and logarithmic convention. The graph condition is essential large girth, so $o(n)$ short cycles for each fixed length bound are allowed.
* [Section 4.1, pp. 246–247](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=44) gives the fixed-point formula, defines the two starred extrema, identifies them and states the predicted limit for $1\lt q\lt2$. The prediction is unnumbered. The discussion cites Remark 3.53 for the branch $(d-2)w\le q$. The new argument includes the region **above** that threshold and covers every essentially large-girth sequence.
* The [proof](limit.md) treats three statements separately. In the printed equality between a log rate and a growth factor the units disagree. After restoring consistent units, the unrestricted first-quadrant angular maximum still fails. The fixed-point prediction with $R\ge1$ holds and is equivalent to the corrected angular prescription. The explicit quartic counterexample concerns the angular domain. The main contribution is the general computation of the growth rate.
* [Bencs and Csikvári, Theorem 1.3 and the paragraph following it](https://arxiv.org/pdf/2105.06798#page=2) treat $x\ge1$, $0\le y\le1$ and discuss a more general conjecture on the existence of Tutte limits. The [consequence here](tutte.md) completes $x\ge1$, $y\ge0$ by combining earlier results with (2) and a separate argument for $x=1$. This is a partial result on that broader conjecture.

## Earlier announcement and scope

A further check during the publication handoff changed the priority assessment.

- The [RS&A 2025 abstract in Vienna](https://dmg.tuwien.ac.at/rsa2025/) for Márton Borbényi's talk states an almost-sure result for **random** regular graphs and $`1\le q\le 2`$, with Ferenc Bencs and Péter Csikvári.
- The [Durham seminar archive, 2 April 2026, entry 107968](https://www.maths.dur.ac.uk/seminars/pastseminars.html#107968), lists **Random cluster model on locally tree-like regular graphs** by Borbényi. It describes the free energy on a locally tree-like sequence for $`q>1`$, in ongoing work with Bencs, Csikvári and Endre Csóka. See also [Borbényi's research page](https://www.renyi.hu/~borbenyi/research.html). The abstract gives neither a formula nor a proof to compare with the two printed maxima. This is a prior announcement of the overlapping free-energy result. We make no priority claim in that range.
- The parameter $`0\lt q\lt1`$ and the connectivity endpoint fall outside both announcements. Via $`q=(x-1)(y-1)`$ this supplies the region $`x>1`$, $`y>1`$, $`(x-1)(y-1)\lt1`$, as well as $`x=1`$ and $`y>1`$ by a different argument. The formula for $`1\lt q\lt2`$ follows from the same component interpolation. The distinction between the fixed-point and angular formulas is an additional source correction. The general Tutte conjecture is not claimed here.

The journal article [Bencs and Csikvári, *Evaluations of Tutte polynomials of regular graphs*](https://doi.org/10.1016/j.jctb.2022.08.003) and its [preprint](https://arxiv.org/pdf/2105.06798#page=2) ask about a range of parameters considerably larger than the known rectangle. The [Tutte proof](tutte.md) uses Theorem 1.3 in its stated range and [the random-cluster paper, Theorem 1.1](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=3) for $`q\ge2`$.

## Bounded prior-resolution search

The search used the title, DOI and preprint identifier, authors with and without accents, terms for the random-cluster and Potts models, free energy, Bethe recursions, regular graphs, tree-like limits, high girth, external fields, Tutte evaluations and reliability. It included both branches and repository issue and PR history, the authors' pages and papers, indexed literature, arXiv, Semantic Scholar citing records, OpenAlex, Crossref, DataCite including Zenodo, AI theorem and preprint indexes, personal repositories and formalization collections. Both the title and the parameter range matter here.

* [Basak, Dembo and Sly](https://arxiv.org/abs/2312.16008) start with integer $q\ge2$ for the Potts model. [Can and van der Hofstad](https://arxiv.org/abs/2503.17636) develop an external-field comparison for $q\ge2$. These do not supply the limit for $1\lt q\lt2$.
* [Li](https://arxiv.org/abs/2611.05794) studies dynamics on random regular graphs and related locally tree-like graphs. The theorem here determines a partition function on all sequences under the stated short-cycle hypothesis. [Van der Hofstad, Huang, Müller and Ruszel](https://arxiv.org/abs/2610.10034) study the Potts model on random regular graphs. [Tang and Zhang](https://arxiv.org/abs/2609.11578) study correlation inequalities below one.
* GitHub searches included the project, the Omega tracker, Principia, AI result collections and formal-conjecture repositories. The coauthor and regular-graph hits checked concerned other questions. Prior work on the Tutte polynomial and graph orientations does not by itself give this interval of random-cluster weights.

The renewed check included the two authors' questions and the case $`0\lt q\lt1`$, component preservation, connected spanning subgraphs, network reliability, the corrected angle, the authors' seminar records and the current project. The 11 Semantic Scholar citation records for the random-cluster article concerned mixing, the Potts model, Ising models, conductance and random graphs. Additional checks included the Tutte references, the Omega tracker, Principia, Lee Marshall, Mathlib and formal libraries, OMA, Justin Sun Prize submissions, graph and manuscript indexes, Hexagon, Palomar and aiXiv. No matching proof for the range $`0\lt q\lt1`$ or the general connectivity endpoint was located in this bounded search. OpenAlex citing requests were throttled, some repository trees were truncated and intermittent connection failures limited coverage. The search cannot establish priority.

## Author checks

Reading the proof requires no numerical assumption. The main points checked were the following.

1. At vertex deletion, the probability that no edge joins a specified component is $b^h$ even when it touches several branches. The replacement of coefficients introduces errors at only a bounded number of components for each deletion. At each fixed depth the radius goes to infinity **before** the depth increases.
2. The scalar fixed point is simple at $z\lt1$. The derivative bound on any compact subinterval through zero justifies integration. At $z=1$ the uniform estimate for $q\gt0$ and the separate repair argument at $q=0$ avoid assuming differentiability at the transition.
3. The fixed-point reciprocal, derivative of the variational expression, angular parametrization and degree-four obstruction were checked by direct algebra.

Run `python3 -I -B check.py` in this directory. The script uses standard-library rational arithmetic. It checks 128 root deletions with and without boundary marks, including cycles and a complete graph where children can reconnect, 64 logarithmic derivative identities by summing edge configurations, the exact tree recursion on a six-vertex tree, 360 parameter sets for scalar formulas, and the angular counterexample. These are finite consistency checks. They do not prove convergence.

No independent mathematical review or Lean verification has been performed. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) was in effect when preparing the package.
