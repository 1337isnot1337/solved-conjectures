# Sources and checks for the independent-set ratio

## Target

[Issue 1919](https://github.com/1337isnot1337/solved-conjectures/issues/1919) continues the repository's [padding and bipartite note](NOTE.md). The [new argument](RATIO.md) addresses Conjecture 1 in Section 5 of Ewan Davies, Matthew Jenssen, Will Perkins and Barnaby Roberts, *On the average size of independent sets in triangle-free graphs*, [Proc. AMS 146 (2018)](https://doi.org/10.1090/proc/13728). The statement is on [page 10 of the preprint](https://arxiv.org/pdf/1606.01043v2#page=10) and [page 11 of the accepted version](https://eprints.lse.ac.uk/86642/1/Davies_Average%20size%20of%20independent%20sets_2018.pdf#page=11). Their occupancy quantity is the expected **size** of the sample in this section.

The full factor $`4/3`$ would, by their Lemma 1, give an upper bound with leading constant $`3/4`$ for $`R(3,k)`$ on the scale $`k^2/\log k`$. Any fixed factor above one would matter in the sparse regime. The authors' Theorem 6 gives a gain $`a/n`$ at activity one. This degenerates in precisely that regime. The residual graph method replaces this small parameter by a function of its logarithm. It does not give a fixed factor. One possible next step is to find exchanges that remove some of the original sample and allow a larger gain than extension alone.

The neighboring high-minimum-degree Conjecture 2 was [disproved by Zheng et al., Appendix C.3](https://arxiv.org/pdf/2608.16977#page=37). They explicitly separate Conjectures 1 and 3. We make no claim on Conjecture 3 or on the general clique-free setting. The earlier [average-degree occupancy result](https://github.com/1337isnot1337/solved-conjectures/issues/497) bounds the mean from below and uses related local conditioning. The [degree-sequence question](https://github.com/1337isnot1337/solved-conjectures/issues/1873) also asks for a lower bound on the mean.

## Inputs and scope of the priority search

* [Radziszowski and Kreher, *Minimum Triangle-Free Graphs*](https://cs.rit.edu/~spr/PUBL/paper18.pdf#page=1) give the minimum edge bound for triangle-free graphs without independent sets of size $`k+1`$. We take $`k=\alpha(H)`$ when $`H`$ is nonempty. The empty case is immediate.
* [Shearer, *A note on the independence number of triangle-free graphs, II*](https://doi.org/10.1016/0095-8956(91)90080-4) gives the discrete degree-sequence bound. [Martinsson and Steiner, *Local Shearer bound*, Theorem 2.1](https://arxiv.org/pdf/2501.00567#page=4) give the simultaneous weighted probability bound. Their [published article](https://doi.org/10.1017/fms.2025.10112) is titled *Random independent sets in triangle-free graphs*. The residual graph is an induced subgraph, and the vertex weights used for that theorem are positive.
* On 12 December 2026 the search included the primary source, the 69 accessible Semantic Scholar citation records, arXiv, Crossref, DataCite, the [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/165), problem lists, author pages, the AI research indexes, Omega, Principia, Lee Marshall, Palomar, Hexagon, GitHub issues and repositories, prize submissions, Mathlib and formal-conjectures. Search terms included the title, source identifiers, authors, conjecture number, the ratio, the factor and the Ramsey implication. OpenAlex was rate-limited and some author, Wikipedia and X pages were inaccessible. The search was bounded. It did not establish priority.
* The repository comparison included open and closed issues and PRs, main at `7fc643ae8` and research at `24812634a`. The same-source padding argument addresses a different question. No earlier resolution of Conjecture 1 was located.

## Author checks

Run `python3 -I -B research/davies-jenssen-high-degree-padding/RATIO-check.py` from the repository root. It checks the two counting identities at every vertex for both uniform and varying rational activities, the edge bound, the strict linear inequality and its density consequence on all 6,228 labeled triangle-free graphs of orders one through six, a total of 12,456 activity cases. It also evaluates Shearer's recurrence through 21 exactly.

These computations exercise the identities and arithmetic. The existence of the simultaneous extension uses the cited theorem and the analytic argument. No independent review, refereeing or Lean verification has been performed for this note.
