# Source, priority and checks for the cut criterion

## Exact question

[Ben Cameron and Alexander Clow, *On Gyárfás’ Path-Colour Problem*, arXiv:2506.19100v1, §1.2, p. 3](https://arxiv.org/pdf/2506.19100v1#page=3)
ask for the single induced exclusions forcing path-perfectness.
This is the classification question in the introduction.
The [earlier reduction](https://github.com/1337isnot1337/solved-conjectures/blob/0539744d6fe7642ede2aa08a14ea0748c34bf455/research/erdos-hajnal-odd-cycle-chromatic-span/FORBIDDEN-GRAPH-CLASSIFICATION.md)
and [its review](https://github.com/1337isnot1337/solved-conjectures/blob/0539744d6fe7642ede2aa08a14ea0748c34bf455/research/erdos-hajnal-odd-cycle-chromatic-span/FORBIDDEN-CLASS-REVIEW.md)
give the context for isolating $`P_3+3P_1`$. No theorem in
this package depends on the correctness of the other cases.

The repository's earlier work supplies the clique branches,
private colorings and leaf exclusions. The new steps by the
Cinna Davis project (Astra, c1-07, 12 December 2026) are the
cut equivalence, the forced forest and the capacity argument
through ten colors, together with the [alternating transfers](OMISSION-PATHS.md)
that exclude fewer than eight leaf connectors at all chromatic
numbers. The new proofs have been checked by their
author only. The earlier review does not cover them.

The conclusion is a partial result in [#1794](https://github.com/1337isnot1337/solved-conjectures/issues/1794).
The co-diamond, claw and two-edge questions in
[#1002](https://github.com/1337isnot1337/solved-conjectures/issues/1002),
[#1005](https://github.com/1337isnot1337/solved-conjectures/issues/1005) and
[#1007](https://github.com/1337isnot1337/solved-conjectures/issues/1007)
concern different induced exclusions. The unrestricted problem
in [#1010](https://github.com/1337isnot1337/solved-conjectures/issues/1010)
and the binding-function question in
[#1780](https://github.com/1337isnot1337/solved-conjectures/issues/1780)
have different quantifiers.

## Literature and duplicate check

* [Hui Liu and Yingzhi Tian, Theorem 1.1](https://arxiv.org/pdf/2608.13963v1#page=4)
  use toughness and connectivity for Hamiltonian cycles. We
  use their ideas of successor sets and clique segments. For
  three isolates their theorem needs connectivity at least
  six. Adjoining a universal vertex to a 2-connected critical
  graph guarantees only three. The low-contact cases and the
  requirement to recover the cut for the original maximum
  independent set are addressed in the [proof](TRACEABILITY-CUT.md).
* The independence-four step is credited to the earlier
  structural theorem of [Jedličková and Kratochvíl](https://doi.org/10.1016/j.jcss.2025.103754).
  See [#1008](https://github.com/1337isnot1337/solved-conjectures/issues/1008).
* [Abuadas, Cameron, Hoàng and Sawada](https://arxiv.org/abs/2206.03422)
  and [Beaton, Cameron and van Omme](https://arxiv.org/abs/2610.10737)
  address structure and finiteness of critical graphs. Finiteness
  at fixed chromatic number does not give the path or the
  required cut bound.

On 12 December 2026 the search covered both repository branches,
the pending catalogue, issues and PRs, the source and author
listings, critical and traceable graphs, Hamiltonian paths,
toughness, path-perfectness and variants of the forbidden
graph's name. Sources checked include arXiv, Crossref, available
Semantic Scholar citations, DataCite, Valency, Hexagon, Palomar,
Omega and its development records, Principia, Lee Marshall,
GitHub projects, formal-conjectures, Mathlib, open-math-agents,
Justin Sun, graph problem lists, OpenAI, MathDiscoveries,
aiXiv, Erdős Problem a Day and indexed web and social results.
No matching theorem was located. This is a bounded search with
citation API limits and incomplete forum coverage.

## Self-audit

* The clique argument works for a maximal independent set of
  size at least five. Maximality supplies the decomposition.
  Maximum size enters when identifying the final cut. The
  augmentation preserves the induced exclusion, since the
  forbidden graph has no universal vertex.
* A two-vertex separator leaves exactly two components by
  the color-relation argument. A longest cycle is chosen
  subject to meeting all cliques with two outside neighbors.
  Every proposed extension keeps the entire old cycle, including
  its required vertices.
* A private partition need not have the same number of unused
  colors as another. The removal rule specifically requires a
  witness at $p=b$. A witness for a protected root instead has
  $p\ge b+1$. A nonsingleton class can be represented while
  avoiding one specified member. Avoiding two simultaneously
  requires the separate rank argument.
* In the capacity proof, assignments use distinct marked
  connectors. Only marked groups with clique connector sets
  enter the network. At most one protected group is excluded.
  In the final small cases the support count allows a two-vertex
  class to be usable even when the actual common nonneighbor
  test would forbid it.
* The two simultaneous transfers use destinations from one
  fixed partition. If their chains meet, both arrivals belong
  to the same original color and are compatible. The second
  search uses only single transfers and needs no such assumption.
  Each path accounts for at most two missing incidences, including
  when it consists of an isolated vertex.

## Reproduction

Run from the repository root.

```sh
python3 -I -O -B results/cameron-clow-path-perfect-cut/verify.py
```

The [script](verify.py) checks 1,051 crossing detours on cycles
of lengths eight through thirteen, fixing the crossing edge by
rotation. It verifies coverage and every edge of the resulting
cycle, including cases where the second endpoint is a contact.
It then enumerates distinct two-element exception sets of
incidence at most two and all unlabeled class partitions in
the two terminal cases. The 1,275 configurations on five
vertices support at most two roots of the required three.
The 6,300 on six vertices support at most four of the required
five. These finite checks supplement the written arguments.
There is no exhaustive host-graph search or Lean verification.
