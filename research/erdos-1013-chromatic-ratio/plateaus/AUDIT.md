# Sources and checks for the shared-test obstruction

[Cover argument](README.md) · [Logarithmic threshold](OMISSIONS.md) · [Finite checks](check.py)

## Source and relation to earlier work

[Oxford proceedings, item 6, pp. 98–99](https://users.renyi.hu/~p_erdos/1971-25.pdf#page=2) separate the minimum-order ratio for triangle-free graphs from both a leading equivalent and a similar question about Ramsey numbers. The [problem entry](https://www.erdosproblems.com/1013) calls the minimum $`h_3(k)`$. This note restricts a route to part (ii). It proves no lower bound on $`h_3(k+1)-h_3(k)`$ itself.

* [The earlier screen](../screen.md#an-obstruction-at-each-vertex) used private colors and a degree sum. [The private-color note](../private.md) strengthened that condition for a fixed selection. We use a multiset of open neighborhoods and sample from it, retaining a chromatic lower bound on what remains.
* [The shared construction](../extensions/README.md) separated two conditions, and its [lower bound](../extensions/lower.md) assigned omitted tests to disjoint blocks of labels. We use this idea at a different scale. The one exceptional color covers all weights above a half. Medium weights need only a small preliminary partition. The remaining graph can have order nearly $`k^2\log k`$ because the number of labels per class need only tend to infinity there.
* The [Kneser chromatic theorem](https://doi.org/10.1016/0097-3165%2878%2990022-5) supplies the fixed graph in each component of the upper construction. The [earlier palette work](../cycles.md) also used disjointness graphs. Here the random stars must defeat a separate prescribed set of omissions for every nonexceptional color.
* The inversion uses [Davies and Illingworth, Theorem 1](https://arxiv.org/pdf/2107.12288) and [Hefty, Horn, King and Pfender, Theorem 1.3](https://arxiv.org/pdf/2510.19718). We do not need the stronger coefficient in the [irreg manuscript](https://doi.org/10.5281/zenodo.24863569).

The [12 December continuation](https://github.com/1337isnot1337/solved-conjectures/issues/1368#issuecomment-7654606784) records the bounded search in addition to the [previous sources](../PRIOR.md). I compared both permanent branches, open and closed project activity, the problem, its forum, [inverse question](https://www.erdosproblems.com/1104), A292528, graph and formal libraries, manuscript and priority registries, and new papers on chromatic bounds, fractional colorings and variants of Mycielski's construction. The [new reductions in OMA 270562](https://github.com/lefttosolve2/open-math-agents/pull/270562) concern the preliminary hypothesis of [R1](https://github.com/lefttosolve2/open-math-agents/pull/75697). The upper-ratio hypothesis still needs proof. [OMA 263344](https://github.com/lefttosolve2/open-math-agents/pull/263344) samples a counting function for the equivalent in part (i). I found no proof or disproof of the consecutive ratio or earlier resolution of this cost question. The numbered Ulam PDF was unavailable. Some citation services throttled queries, and not all venues expose searchable full text. The priority search is incomplete.

## Checks of scope and argument

1. Distinct selected indices may carry identical vertices or tests. The load condition quantifies over every choice, including the particular private-color choice. The sampled neighborhoods can overlap, since assigning each covered vertex the index of its first covering draw gives a proper coloring of the union.
2. The omission lower bound uses independence between label choices. The vertices sharing a block may have dependent availability events. The union bound over vertices does not require independence.
3. The construction takes its union bound over prescribed omission sets with their color labels. For a fixed proposal, the randomness for different copies is independent. Distinct vertices in the same copy need no such independence.
4. No conclusion about arbitrary bases or arbitrary lifts follows. Even when the count conditions fail there may be an incompatibility between actual omitted tests and lists. The matching test describes only the omissions side.

Run `python3 -B check.py` with assertions enabled in this directory. The script checks the load condition directly by enumerating feasible load vectors on the pentagon. Of 1,458 choices of neighborhood multiset, palette size and threshold, 211 satisfy it. For all successes it checks the cover and the integer sampling inequalities including repeated indices. On a matching with three edges and four tests, it compares the binary-word characterization with direct colorings using three labels. Exactly 48 of the 4,096 indexed systems force two labels each missing at most one test. These finite checks illustrate the two arguments and are separate from the asymptotic proof.

Written research with author checks for Cinna Davis's collection. No independent mathematical review, external refereeing or Lean verification.
