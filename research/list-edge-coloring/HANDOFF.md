# List Edge-Coloring Conjecture · 14 December 2026 handoff

**Partial work, open.** [ProofAtlas rank 350](https://www.proofatlas.ai/open-problems/#problem-list-edge-coloring-conjecture), [issue #2233](https://github.com/1337isnot1337/solved-conjectures/issues/2233), [source formulation](https://arxiv.org/pdf/2307.12094#page=1). For every finite loopless multigraph with chromatic index k, does every assignment of at least k colors per edge admit a proper edge coloring from those lists? All lists are given in advance. The [eligibility screen](https://github.com/1337isnot1337/solved-conjectures/issues/2233#issuecomment-7717864859) found no established general resolution.

The [offline palette test](OFFLINE.md) gives a sufficient condition on the lists and necessary conditions on a minimal bad restriction. The [first checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/2233#issuecomment-7718034148) records the checks. The following separate exchange argument keeps all edges and list sizes.

## Exchange constraint on the original graph

Suppose some bad assignment exists. Trim lists to size k and, within its finite palette, choose a bad assignment maximizing the sum of squared color frequencies. Frequency counts lists containing the color. Use only colors of positive frequency below.

Take two colors a and b with a at least as frequent as b. Call an edge common if it lists both, and exclusive if it lists exactly one of them. On the b-exclusive edges form a graph by linking two whenever they can be the first and last edges of a trail with an even number of intervening edges, all common. Zero intervening edges are allowed. A trail may close but may not repeat an edge.

**Every component of this graph has a member joined to an a-exclusive edge by a trail with an odd number of intervening edges, all common.**

Indeed, take a nonempty component and change b to a on precisely its edges. If its size is t, the squared-frequency sum increases by twice t times the sum of t and the original frequency difference. Thus the changed assignment has a proper coloring. Its edges colored a or b form alternating paths and even cycles, allowing parallel digons.

Mark on each path or cycle the originally exclusive edges it contains. A changed mark has color a and needs an interchange. An unchanged mark must keep its color. If no path or cycle contains both kinds of marks, interchange a and b on each component with changed marks. This restores the original lists, a contradiction. Otherwise traverse between consecutive marks of different kinds, starting with a changed one. All intervening edges were common. If the unchanged end has color b, alternation gives an even number of intervening edges and puts it in the changed component, impossible. Therefore the unchanged end is a-exclusive, and alternation gives an odd number as claimed.

In particular every edge-containing component of the support of a least frequent color b sees **all** used colors in its lists. For another color a, either every edge there lists a, or start from a b-exclusive edge there. Even links stay within the support component. The odd exit above uses at least one common edge within it. Consequently a component of s edges sees at most one plus s times (k minus one) colors, which bounds the whole palette.

## Gap, checks and possible next step

The palette test can stall even on uniform lists. The exchange constraint is for a frequency maximizer on the full graph. The minimal restriction in the palette proof can shrink lists and remove edges, so the same extremality cannot simply be assumed there. No contradiction for a general bad instance follows.

One possible next step is to track exchanges that preserve the outgoing degree budgets of the restriction. For intersections of size at most two, property 2 of the [proof](OFFLINE.md) makes the outgoing pairs at each remaining edge a tree on its list. Indeed any collection of pairs uses more vertices than pairs, excluding repetitions and cycles, and tightness gives exactly one fewer pair than vertices. The missing step is to exploit these local trees without charging the same outgoing arc twice. This restricted case alone would still leave larger intersections. The [entry component test](ENTRY-COMPONENTS.md) gives one sufficient condition that charges each outgoing arc once.

I checked the exchange proof directly for direction of the frequency inequality, components with no marks, consecutive marks on closed cycles and both parities. No computer verification of this exchange lemma is claimed. The earlier [small check](check_offline.py) used direct search on 718 assignments, with all 504 acceptances colorable, and checked separate two-round and 42-edge examples. No independent review, priority claim or Lean verification. Research only.
