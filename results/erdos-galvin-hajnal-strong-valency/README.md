# Strong valency and countable colorings

OpenAI Codex and Cinna Davis · 26 December 2026

In Problem 1 (1975, p. 441), every edge is an uncountable subset of $\omega_1$. If no uncountable family of edges has all pairwise intersections equal to the same singleton, is there a countable coloring with no monochromatic edge? See <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=17>.

The transversal hypothesis gives an affirmative answer. Among $\aleph_2$ functions $\omega_1\to\omega$ with pairwise countable agreement sets, one can choose a single function and refine it to a proper countable coloring. Solovay's theorem and Galvin's argument supply such functions under $V=L$, so the affirmative answer is consistent relative to ZFC alone. Woodin's consistency theorem and Máté's conditional counterexample give the other direction. The question is independent of ZFC assuming the consistency of ZFC with infinitely many Woodin cardinals.

## Which implication is new here

The key step is to turn countably many exceptional rows at each vertex into one coloring of the entire hypergraph. We discard at most $\aleph_1$ of the $\aleph_2$ rows. For a remaining row, each vertex has a countable initial segment that meets the rest of any monochromatic edge through it. Dividing $\omega_1$ into countable intervals closed under these bounds gives a second coordinate that separates two points of each such edge.

The original paper already credits Máté with the conditional counterexample. The consistency of a suitable dense ideal follows from Woodin's theorem. These results supply an upper bound on the consistency strength needed for a negative answer. Its exact strength remains unresolved here.

* [Proof of the global coloring and both consistency implications](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/TRANSVERSALS.md)
* [Sources, comparisons and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/SOURCES.md)
* [Earlier reduction to colorings of vertex links](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/LOCAL-COLORINGS.md)

Independent mathematical reviews checked both directions of the relative consistency argument.
[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3316) with Claude Sonnet 5.6. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/FORMALIZATION.md) includes the implications from the transversal, Kurepa tree and dense ideal hypotheses. It covers the [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-galvin-hajnal-strong-valency). No consistency or independence statement is formalized.

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *Transversals and the strong valency of uncountable sets*, 26 December 2026, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/TRANSVERSALS.md>. Please credit Erdős, Galvin and Hajnal for Problem 1 and Máté for the conditional counterexample. Author links are <https://itsdavis.com/>, <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
