# Source and prior-resolution check for the sharp clique ratio

Checked on 11 December 2026 for [issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).

## Which problem?

In [the Erdős problem archive](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html)
and [Chung's survey, question 66](https://fanchung.ucsd.edu/wp/ramsey_survey.pdf#page=14),
the objective is the largest constant $`c`$ for which infinitely many orders
$`n`$ admit a graph with

```math
\frac{\mathrm{cp}(G)}{\mathrm{cc}(G)}>cn^2 .
```

Both parameters concern edge sets. The partition must be exact, while the
cover may use an edge many times. In particular, methods bounding the
partition number alone can lose the entirety of the dependence on the
denominator. The original
[Erdős–Faudree–Ordman paper](https://www.renyi.hu/~p_erdos/1988-04.pdf)
([DOI](https://doi.org/10.1016/0012-365X(88)90197-5)) gives the construction
behind the lower bound $`1/64`$. The existing
[reduction and construction](REDUCTION.md) already give a strict witness
at $`1/56`$ for infinitely many orders. An upper bound at that value would
answer the original strict question, including its endpoint.

Two recent papers, [arXiv:2608.11536](https://arxiv.org/abs/2608.11536)
and [Ning, arXiv:2609.20305](https://arxiv.org/pdf/2609.20305#page=2),
concern the **difference**. Ning explicitly separates the ratio problem.
An extremizer for the difference may have growing cover number, which
would give zero in this normalization. Likewise,
[bounded simplicial defect](https://arxiv.org/abs/2609.20871) and Erdős
problem [81](https://www.erdosproblems.com/81) concern restricted graph
classes and bounds on the partition number. The survey's internal
question number is not an Erdős Problems database identifier.

## Scope of the search

- I checked the existing research series, the two repository branches,
  issues and pull requests for the authors, title, identifiers,
  ratio and partition/cover wording. The exact work I found here is
  tracked in #990. I am continuing that work. The existing star, square,
  triangle-free and complement-matching cases have different hypotheses
  from the unrestricted question.
- I searched the original authors, the Memphis and Chung formulations,
  the title, DOI, terms for the ratio in both orders, the known constants,
  recent preprints, the authors' pages and the indexed discussion of
  the question. [Cavers' essay](https://uwaterloo.ca/combinatorics-and-optimization/sites/default/files/uploads/documents/mike-cavers.pdf)
  surveys related partition and cover questions. The later
  [cycle powers paper](https://arxiv.org/abs/2610.15635) studies covers
  by equivalence subgraphs.
- I checked the citing titles and available abstracts via Semantic
  Scholar and [OpenAlex](https://openalex.org/W1996059007). The latter
  returned 27 records in a citing-works query, including duplicate
  editions, although the source record initially reported 29 citations.
  OpenAlex returned no citing works for
  [Ning's preprint](https://openalex.org/W7213599420). Some metadata
  records have no abstract. These databases can miss recent work.
- I checked DataCite (including the preprint and deposit channels),
  Hexagon, Palomar, GitHub searches including the Omega tracker,
  the Justin Sun Prize, Open Math Agents and personal repositories,
  the formal-conjectures statements and discussions, local Mathlib
  and Principia sources, Lee Marshall's results, the OpenAI manuscript
  index, Math Discoveries, graph-theory-AI catalogues,
  open-problems-catalog, count-ex-machina, AIxiv, Erdős problem indices
  and indexed forum and social-media searches. I found no dedicated
  numbered Erdős Problems thread for this exact ratio. No numerical
  Ulam filename can be inferred from the survey number.
- The negative search has limits. The recursive Omega tree listing was
  truncated, some queries were rate-limited or rejected, and web
  indexing of repositories, social posts and personal sites is
  incomplete. I found no earlier determination of the sharp constant.
  This is a bounded negative finding.

## Research direction

The longstanding question compares two classical extremal parameters.
In the reduction, even a bounded cover number can leave exponentially
many overlapping membership types. The approach here uses whole covering
cliques at once. It prices high-score paths using scores on the two
diagonals of their middle four-vertex profiles. Excluding a range of cover
numbers advances the unrestricted bound. It leaves the original question
open for any remaining cover numbers.
