# Sources and scope for the binary partition bound

The [binary partition argument](PROFILE-REFINEMENT.md) is a restricted theorem
for the first question of [Erdős #611](https://www.erdosproblems.com/611).
[Issue #830](https://github.com/1337isnot1337/solved-conjectures/issues/830)
tracks the general question. This is a research note, without independent
review or formal verification.

## Statements

The problem archive cites [Erdős, Gallai and Tuza](https://doi.org/10.1016/0012-365X(92)90681-5).
For the exact statement I used the archive and
[Cooper and Hollars, Conjecture 1.1](https://arxiv.org/pdf/2607.15486#page=2).
I could not retrieve the original paper scan from the Rényi site.
Taking complements changes each maximal clique to an inclusion-maximal
independent set. The [stronger question in Section 7.2](https://arxiv.org/html/2607.15486v1#S7.SS2)
asks for a transversal of just the large members, with no lower bound
on the other members. That is the conclusion proved here for graphs
admitting the indicated partitions.

## Comparison

* The repository's [mesh argument](BOX-NEIGHBORHOODS.md) uses enlargement
  of unions of large geometric traces. The new argument counts the distinct
  depths of full cells in a binary partition. A single neighborhood can
  cut one cell at every level and have a full piece at a positive fraction
  of those levels. Charging for every such piece separately would not prove
  the result.
* The [biclique argument](BICLIQUE-LOAD.md) requires a bound on vertex
  incidence in an edge cover by complete bipartite graphs. The present
  proof counts mixed cells per neighborhood, without charging for the
  number of slots in a full cell.
* [Demin](https://doi.org/10.5281/zenodo.25068865) and the
  [shared tree construction](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/proofs/611/A2_Q1_lower_tree_banks/SHARED_TREE_BANKS.md)
  concern lower bounds. The latter project
  [reports](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/LEDGER.md)
  order $`n/\log n`$ and positive results for several graph classes,
  including graphs whose complements exclude a fixed induced forest.
  I do not rely on their validity here.
* [Andrei](https://github.com/IulianRobert94/erdos611-clique-transversal)
  treats the second question. The
  [connected reduction](https://github.com/lefttosolve2/open-math-agents/pull/230979),
  the [near-complete special cases](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/611.lean)
  and the [partial answer in goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7889)
  leave the unrestricted first question.

On 11 December 2026 I screened the archive and forum, both repository
branches, issues and pull requests, recent papers and citation metadata,
DataCite, GitHub project records, Lean trackers and proof registries
against the [venue checklist](../../docs/prior-art-venues.md).
The searches used the paper identifiers, authors, problem number, hollow
graphs, maximal independent sets, clique transversals and partition
terminology. Some checks used only titles or paths. OpenAlex rate-limited
searches and citation lists, and the numbered Ulam file was unavailable.
This bounded search found no resolution of the unrestricted statement
or proof of this particular partition bound.

## Finite checks

Run [the checker](check_profiles.py) with Python 3. It enumerates all
256 subsets of eight slots. It checks the packing bound and one-step
score increments, makes 69,984 comparisons under inclusion, and checks
the two generation inequalities for 1,107 nonempty selections of full
cells at distinct depths. These finite tests exercise the counting
lemmas. The asymptotic argument is in the proof.
