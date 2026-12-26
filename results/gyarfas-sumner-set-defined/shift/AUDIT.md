# Source and proof audit for the two shift-graph problems

**12 December 2026.** This audit concerns one [written theorem](PROOF.md)
covering two questions and the [November proof on research](https://github.com/1337isnot1337/solved-conjectures/blob/fffbd411f9499503a0b8330db517ac3ca7af1160/research/gyarfas-sumner/finite-shift-unions.md).
I checked the argument against the primary source and searched for prior
answers. This is a repository audit. There is no independent referee
report or Lean verification. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
applies to the publication.

## Target and attribution

Sarosh Adenwalla, Samuel Braunfeld, Tomáš Hons, John Sylvester and
Viktor Zamaraev, *Set-defined graph classes: χ-boundedness meets
tropical algebra*, [26 July v1, Problems 1.10 and 1.11](https://arxiv.org/pdf/2607.23754v1#page=8),
[20 November v2, Problems 1.13 and 1.14](https://arxiv.org/pdf/2607.23754v2#page=8).
The text of both questions agrees between versions. The current PDF
matched v2 in the 12 December check.

* Problem 1.13 asks for each fixed tree in every sufficiently
  high-chromatic **subgraph** of a shift graph. Arbitrary edge
  deletion matters. The definition before Theorem 1.2 in v2 uses an
  induced subgraph of a canonical two-dimensional shift graph for
  the term *shift graph* itself. Lemma 6.5 handles that induced case.
  It does not allow the deletion of selected edges of the representation.
* Problem 1.14 takes two shift graphs, each of high chromatic number,
  and asks for the induced tree in their union. A tree induced in
  one summand may acquire chords in the other. The proof controls
  those chords directly and allows arbitrary edge deletions and any
  fixed number of summands. It only needs one high-chromatic summand.

The research commits are attributed to Cinna Davis. The repository
record on 24 November includes [the first problem](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7125090371),
[the second](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7125176811)
and [the unified result](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7125536522).
The publication uses the same argument and gives its constants after
reduction to dimension two. The three research notes count as one
result. [Issue 320](https://github.com/1337isnot1337/solved-conjectures/issues/320)
concerns the larger Gyárfás–Sumner question. [Hodor, Illingworth, Micek and Steiner](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean#L9-L14) give the general qualitative theorem.

## Proof checks

1. **Representations.** For an increasing tuple, the prefix precedes
   the suffix lexicographically. Two ranks determine their pair
   of tuples and hence the original vertex. Equality of a second
   and a first rank is exactly the shift relation. Separate choices
   in different colors are harmless. Isolated padding cannot increase
   the chromatic number of a nonempty constituent.
2. **Pinning.** A pin is a constraint at each red source separately.
   Edge restriction preserves it. In a failed layer, each source
   supplies a list and the list index is fixed on an edge class.
   It need not denote the same numerical label at two different
   sources. The layer bounds combine multiplicatively across edge
   classes and additively across vertex classes. A color with both
   coordinates pinned bounds the outdegree by one because its pairs
   are injective. The zero-extra-color case has its own degree bound.
3. **Freshness.** One old red label can exclude only one candidate,
   because all candidates have the same red first label. In an extra
   color only an unpinned label on a candidate can disqualify it.
   Disjointness of the candidate label sets makes the same count work
   even against earlier pinned labels. This prevents any omitted red
   edge from spoiling inducedness. Reversing an extra shift requires
   reversing the label order as well. The resulting second labels
   are fresh and distinct, forcing at most one incoming arc per color.
4. **Level selection.** Pruning never drops an ancestor of a retained
   vertex. Only ancestor distances are recorded. Immediate host levels
   are joined by red edges, so every depth can reach the last one.
   There are $`H+1`$ depths and at most $`H`$ starting points for paths
   of fewer than $`h`$ steps to the last depth. This justifies taking
   the sum defining $`H`$ directly in place of the original upper bound
   $`(b+2)^h`$. The shortest path can skip levels. Its skipped-level
   edges are genuine extra edges uniformly across the retained branches.
5. **Incomparable vertices.** The conditional probability argument
   reveals the branch of one child at the common ancestor. It does
   not reveal the entire injection there. The other specified child
   is conditionally uniform on the remaining branches, even given
   all choices below the exposed child. Both directions of every
   incomparable pair enter the union bound. The selected copies are
   induced in the full union.
6. **Endpoint and scope.** The recursion decreases the number of
   unpinned positions at each nonterminal stage. It is finite for fixed
   $`T,k`$. The extension to fibers of size at most $`L`$ uses
   independent numberings, hence up to $`L^k`$ parts. No uniformity
   in $`L`$ follows. The shift-colorable constituents in v2 Theorem 1.2
   need not have injective or bounded-fiber maps. Neither v2 Conjecture
   1.11 nor the general Gyárfás–Sumner conjecture follows here.

## Reproducible finite checks

Run `python3 check.py` in the directory of [the checker](check.py)
using the standard library with assertions enabled. On 12 December the
checker compared the two arc tests on all 12,805 ordered pairs of
increasing tuples on eight labels, summed over dimensions two through
eight. It also enumerated every directed path ending at the last
level for the simple depth graphs in the following table. It checked
the short-path count at every target height and tested all shortest
paths for chords.

| Host height | Extra colors | Graphs | Shortest paths skipping levels |
| --- | --- | --- | --- |
| 6 | 0 | 1 | 0 |
| 8 | 1 | 40,320 | 237,234 |
| 6 | 2 | 9,856 | 49,917 |

These checks exercise the rank reduction and the depth argument.
The theorem uses the written proof for all parameters.

## Bounded prior-answer search

On 12 December I searched terminology including *shift subgraphs*,
*unions of shift graphs*, *induced trees*, *set-defined classes*,
*shift-colorable*, *Gyárfás–Sumner* and its unaccented spelling,
the source authors, both sets of numbers and arXiv:2607.23754.

* Both permanent branches, issue and PR searches and the 24 November
  history led to the three versions in the same research thread.
  The catalogue's other uses of shifts, including [bipartization](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-arbitrary-cardinal-bipartization),
  have different conclusions.
* I checked arXiv, DataCite including Zenodo, Figshare and Valency,
  Crossref, author publication pages including [Sylvester](https://j-sylvester.github.io/)
  and [Zamaraev](https://www.victorzamaraev.com/publications/), and
  the [Erdős 738 discussion](https://www.erdosproblems.com/forum/thread/738).
  The [general polylogarithmic bound](https://arxiv.org/abs/2611.06699)
  depends on the number of vertices. [The earlier path-induced
  result](https://arxiv.org/abs/2302.08922) leaves edges between
  different branches uncontrolled. The [biclique exclusion theorem](https://arxiv.org/abs/2308.14010),
  [critical-subgraph analysis](https://arxiv.org/abs/2601.16342) and
  [induced full 4-sun paper](https://doi.org/10.6084/m9.figshare.35214385)
  ask different questions.
* Semantic Scholar returned two citing works for the source. [Johnson
  graph model theory](https://arxiv.org/abs/2610.40054) discusses
  set-defined graphs as a direction. [Nguyen and Walczak](https://arxiv.org/abs/2609.40192)
  analyze a construction excluding high-chromatic four-cycle-free
  subgraphs. Neither addresses forced induced trees. The returned
  citation of the polylogarithmic paper gives [a subpolynomial bound
  for degree-bounded families](https://arxiv.org/abs/2611.41156).
  OpenAlex indicated two and one citations respectively, but its
  list requests were rate-limited. OpenCitations returned empty lists.
* Other checks included GitHub issues, PRs and repository searches,
  Mathlib and formal-conjectures indices, open-math-agents, Principia,
  the Omega and ai-math-results collections, the Justin Sun prize,
  OpenAI's manuscript index, graph-theory-AI, count-ex-machina,
  open-problems-catalog, Hexagon, Palomar, mathdiscoveries,
  erdosproblemaday, aixiv, Wikipedia and indexed social posts.
  Formal search hits included special tree families such as paths
  and radius-two trees. One Hexagon spelling returned an error.
  An index or web query does not search every proof body or private
  communication.

I found no prior answer to either exact problem within these checks.
The result is a written claim subject to further mathematical review.
