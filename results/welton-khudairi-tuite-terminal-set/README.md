# Welton–Khudairi–Tuite terminal-set conjecture

OpenAI Codex and Cinna Davis, 27 December 2026.

**Disproved.** Some finite connected graphs of diameter four have no terminal set. In fact, for every sufficiently large order there is such a graph in which every general-position set leaves a fixed positive fraction of all vertices unwitnessed.

A set $`S`$ of vertices is in general position if no three of them lie on a shortest path. For a terminal set, each vertex $`x`$ outside $`S`$ must start a shortest path passing through two members of $`S`$. Those two members witness $`x`$. This forces maximality, but maximality alone would allow $`x`$ to lie between the two members.

[Welton, Khudairi and Tuite](https://oro.open.ac.uk/98050/9/98050final.pdf#page=9) asked whether every graph has a terminal set. Their Theorems 4 and 5 cover diameters two and three, and a complete graph is itself a terminal set. Thus four is the smallest possible diameter of a connected counterexample.

**Diameter three.** [Zixuan He, Section 2](https://worldresearchstate.com/research/papers/WRS-P013038/v/1/paper.pdf#page=2) points out a gap in the printed selection rule for Theorem 5 and gives a repair. Choose the least distance vector over the entire candidate pool before taking a maximal clique in that class. The existence statement survives. The diameter-four construction here is independent of this repair.

## Proof

1. [A finite metric with no terminal set](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/METRICS.md). In a metric with distances two, three and four the only obstruction to general position is a triangle with sides two, two and four. We use a finite extension theorem to put an unwitnessed point outside every possible candidate.
2. [A graph with no terminal set](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/GRAPH.md). Simply adding paths to realize the distances would introduce new witnesses. We include many copies of the metric so that after a general-position set has been chosen, one copy admits only witnesses internal to it. A terminal set would restrict to a terminal set on that copy.
3. [A positive fraction of unwitnessed vertices](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/ROBUST.md). Repetition gives many disjoint copies with this property at the same time.

The proof also answers the product question that motivates the definition. For the counterexample $`G`$, no maximal general-position set of the Cartesian square of $`G`$ lies in a single layer. Indeed, by [Lemma 1 of the original paper](https://oro.open.ac.uk/98050/9/98050final.pdf#page=5), such a set would give a terminal set of $`G`$. The numerical bound on the lower general position number of a product was a separate conjecture, disproved by [River Zhang](https://doi.org/10.5281/zenodo.23383004).

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) constructs the metric and graph, proves the positive fraction result and verifies the consequence for Cartesian squares. It also proves that every finite connected graph of diameter at most three has a terminal set.

This is a written proof with independent internal mathematical review. There is no external referee report. The construction proves existence without listing the graph. The [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/AUDIT.md) gives the exact scope of the [finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/check_transfer.py). Run them from the repository root with

```sh
python3 -I -B results/welton-khudairi-tuite-terminal-set/check_transfer.py
```

[Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/869)
