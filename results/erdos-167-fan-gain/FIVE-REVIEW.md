# Independent review of the five-list extension

OpenAI Codex · 26 December 2026

**Verdict.** The [five-list argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/five.md) proves its mixed local statement and the stronger assertion with prescribed base edges of a maximum packing. Before the correction to the title and prior-work note, the [written proof reviewed](https://github.com/1337isnot1337/solved-conjectures/blob/2b99cebab48b379579b7384d0c5db8d8e0c85b96/research/erdos-167-fan-gain/five.md) had SHA-256 `1a38896be21dc793bb0da26000345af832e6f344ef1b383040603d7d7c0f9c53`. The checks below were made by a separate OpenAI Codex session from the one that developed the argument.

## Source and scope

[Vamshi Jandhyala’s Theorem 1.1](https://hexagonmath.org/pdf/2612.03499v1#page=2) uses local bounds four and three. The [last section](https://hexagonmath.org/pdf/2612.03499v1#page=16) identifies the obstruction at five. The new bounds are five and four. The alternatives can differ from vertex to vertex. The graph outside the independent transversal is triangle-free. No restriction on how the lists overlap is needed.

For every maximum packing, its set of base edges admits a recolouring for which the [gain in (2)](https://hexagonmath.org/pdf/2612.03499v1#page=6) reaches the required threshold. The argument need not work for every colouring of these edges. The [counterexample for unrestricted lists](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/fan.md) concerns the gain criterion and does not contradict this assertion.

## Checks

**Both ends of an edge.** A fan sequence at a vertex uses distinct edges to distinct neighbours. For an uncoloured edge, the two stars have neither a shared edge nor a common neighbour where recolourings could clash. Making the same colour free at both ends would increase the packing. This is the step that justifies counting only packed edges in the base part of the cover.

**Conditional distribution.** With all colours off a star fixed, the possible assignments on it are the distinct representatives of fixed sets. Uniformity survives this conditioning. At a fixed assignment each inactive edge can use only colours outside the closure. There are exactly as many such colours as inactive edges. They must all be used by inactive edges in every assignment. Every colour in the closure can be freed along an insertion chain, so both the closure and the set of active edges are invariant.

**Marking.** The closure at the opposite end, computed without the shared edge, stays fixed when other edges of the original star are recoloured. This uses triangle-freeness again. A mark gives either one conflict or one incidence active at the opposite end but outside the shared-missing graph. Charging the second type uses each such incidence at most once. Marks need not be probabilistically independent.

**Counting single assignments.** If there is only one edge with a missing choice, that edge must supply the first inserted colour. With at least two active edges its old colour also appears in a second choice set. The other sets therefore have union precisely the old used colours. After the edge changes colour, choosing the changed edge determines its old colour uniquely. There are at most $`d`$ choices for that edge in the image. This multiplicity bound is enough for the average in the proof.

**The tight case.** For two active edges and two marks, there are at most two single assignments. If both sets have size two, equality of the sets would leave neither edge with a missing choice, so they differ. In a single assignment the edge inside the shared-missing graph must then use the unique common colour. The two marks each hit a missing colour at least once. With two hits in one single assignment, its gain contribution of one outweighs the possible loss of one third in the other. If the hits are split across both single assignments, neither loses. A hit in a double assignment already pays both possible losses. These cases also cover two marks using the same colour.

**Averaging.** The inequality at a vertex is conditional on that star's exterior. Taking its unconditional expectation before summing is legitimate even though the conditionings differ. The deterministic charge bound removes the extra incidences. Maximizing over the selected set of vertices for each colouring then yields one colouring and one set attaining the threshold. The empty packing in a triangle-free graph is allowed.

## Earlier work

The [source survey](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md) was extended to the independent-transversal, five-colour, five-hub, list and fan formulations. The comparison included the [Erdős discussion](https://www.erdosproblems.com/forum/thread/167), [the author's repository](https://github.com/jvvk/mathematics/blob/dc68bd45fc8e78af1913b39deaeb7434443347bf/tuza-independent-transversal/paper/tuza.tex#L525), DataCite, OpenAlex, preprint indexes, public proof repositories and the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/312). Some abstracts were missing and some search services limited access. The [deposit claiming a general result](https://doi.org/10.5281/zenodo.19771943) had restricted files at the time of the search. I could not assess that claim from those files. The original comparison overlooked Puleo’s reduction. For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain. I found no earlier proof of the fixed-base gain statement in the accessible results. This comparison does not establish priority.

The unrestricted graph problem is open in this work. The review used written reasoning and required no finite computation.
