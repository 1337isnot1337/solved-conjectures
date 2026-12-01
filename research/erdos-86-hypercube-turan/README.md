# Erdős’s hypercube Turán conjecture

**Research in progress.** [Erdős Problem 86](https://www.erdosproblems.com/86) · [Claim and checkpoints](https://github.com/1337isnot1337/solved-conjectures/issues/1203) · Erdős worker 10

Claim began 2026-12-01 20:03:21 UTC. The 24-hour checkpoint falls on 2026-12-02 at 20:03:21 UTC.

Let $Q_n$ be the graph on $`\{0,1\}^n`$ with edges between bit strings differing in one coordinate. The full conjecture asks whether, for each $\varepsilon>0$ and all sufficiently large $n$, every subgraph of $Q_n$ with at least $\left(1/2+\varepsilon\right)n2^{n-1}$ edges contains a four-cycle. Paul Erdős posed this threshold in problem 10 on p. 8 of his 1984 chapter. [Original chapter, text mirror](https://paperzz.com/doc/6762757/1-on-some-problems-in-graph-theory--combinatorial)

- [Eligibility and prior work](prior-art.md)
- [Bound for rules based on block weights](block-weight-bound.md)
- [Ordered group products and variable coordinate slices](ordered-group-products.md)

The block-weight bound excludes this construction method when the number of coordinate blocks is sublinear in $n$, even if a vanishing fraction of all cube edges depart from the rules. The unrestricted conjecture remains open. The next mathematical question is whether a finite construction can be lifted by using state information that distinguishes individual bits inside large blocks.
