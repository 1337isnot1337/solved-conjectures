# The cube question and the comparison theorem

## Status on 11 December 2026

[Problem 1035](https://www.erdosproblems.com/1035) asks for an absolute positive constant $c$ such that minimum degree greater than $(1-c)2^d$ forces a spanning $d$-cube on exactly $2^d$ vertices. The record attributes this to [Erdős (1993), p. 345](https://doi.org/10.1080/16073606.1993.9631741). The original publisher PDF was unavailable during this check. The statement used here agrees with the public record and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1035.lean).

The [new argument](CONSTANTS.md) gives a sufficient missing fraction $(\log d-2\log\log d-20)/d$ for all sufficiently large $d$. This still tends to zero. The obstruction in its final section applies to general bipartite guests and does not give any upper restriction on the constant in the cube problem.

## What was known

[Allen, Böttcher, Skokan and Sudakov, arXiv:2607.17808v2](https://arxiv.org/abs/2607.17808v2) imply the sufficient fraction $\log(d)/(500d)$ for the cube for large $d$. This already supersedes the Sauer–Spencer comparison in the [earlier notes](../NOTES.md). Their Theorems 1 and 2 bound the general bipartite threshold with constants $1/500$ and $164$ in their respective order ranges. Their argument and examples are important prior work. The new upper construction uses a random reduced graph and counts assignments to its types. The new sufficient condition uses an inverse probability matrix and controls column products at the same time as row exceptions.

See the [parallel paper-specific priority check](https://github.com/1337isnot1337/solved-conjectures/blob/be454a8d3bb770575fd87cf1db951fccd922e254/research/abss-triangle-free-packing/SOURCES.md) for the BEC papers, the announcement of Kang–Kim on bounded chromatic number, and graph-theory-AI's larger range of orders for the earlier bipartite constant. Sharp leading constants were not identified in the sources available to us. The scope of the forthcoming work could not be verified.

[OpenAI's September 2026 hypercube Ramsey manuscript](https://github.com/openai/math/tree/main/preprints/The-hypercube-Ramsey-number-has-linear-order-September-23-2026) uses both colors and a constant multiple of the target order. Its common-neighbor laws and column-load arguments are related to the Hall approach. The exact-order question lacks any spare vertices. [Tikhomirov's earlier density result](https://arxiv.org/abs/2208.14568) also has extra vertices.

## Bounded eligibility and duplicate check

The [discussion](https://www.erdosproblems.com/forum/thread/1035) and [Problem a Day report](https://erdosproblemaday.com/report/1035) gave no general solution. GitHub checks included both collection branches, issue and PR history, formal-conjectures, the public tracker and [the finite fourth-dimension project](https://github.com/hangryclaude/erdos1035-tau4), as well as the older Sauer–Spencer proof and special-family work in the open-math-agents and Justin Sun Prize records. I found no such resolution or leading-one guarantee there.

Searches on the cube side used variants of spanning hypercube, spanning cube, embedding hypercubes, minimum degree, the problem number and the source title. They included arXiv, DataCite, the indexed Zenodo, figshare, ResearchGate and Valency records, Semantic Scholar's 22 returned citing records for the 1993 article, Omega issues, PRs and problem names, Principia Math Lean and TeX, Lee Marshall's releases and results tree, Hexagon, Palomar, OpenAI's index, the graph-theory-AI repositories, Math Discoveries, aiXiv and the 10m-u and count-ex-machina catalogues. The corresponding bipartite search used the source identifier, authors, logarithmic improvement, leading constants and packing formulations. OpenAlex citing lists were rate-limited. Some catalogues could only be searched by title, path or exposed metadata. This was a bounded check, with no claim of exhaustive priority.

## Proof tools

The martingale argument uses [Freedman's inequality, scalar version in Theorem 1.1](https://arxiv.org/pdf/1101.3039#page=2). The permutation argument uses [Lu–Székely, Theorem 1](https://people.math.sc.edu/lu/papers/randinj.pdf#page=4). The independent-coordinate bound is proved inline and related to [read-k concentration](https://arxiv.org/abs/1205.1478). For the opposite direction see [Brégman's permanent bound](https://simons.berkeley.edu/sites/default/files/docs/2696/infcomb.pdf#page=9).

The calculations are written arguments. No outside review or Lean verification is claimed. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1151).
