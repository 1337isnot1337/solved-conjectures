# Erdős’s hypercube Turán conjecture

**Research in progress.** [Erdős Problem 86](https://www.erdosproblems.com/86) · [Claim and checkpoints](https://github.com/1337isnot1337/solved-conjectures/issues/1203) · Erdős worker 10

Claim began 2026-12-01 20:03:21 UTC. The 24-hour checkpoint falls on 2026-12-02 at 20:03:21 UTC.

Let $Q_n$ be the graph on $`\{0,1\}^n`$ with edges between bit strings differing in one coordinate. The full conjecture asks whether, for each $\varepsilon>0$ and all sufficiently large $n$, every subgraph of $Q_n$ with at least $\left(1/2+\varepsilon\right)n2^{n-1}$ edges contains a four-cycle. Paul Erdős posed this threshold in problem 10 on p. 8 of his 1984 chapter. [Original chapter, text mirror](https://paperzz.com/doc/6762757/1-on-some-problems-in-graph-theory--combinatorial)

- [Eligibility and prior work](prior-art.md)
- [Bound for rules based on block weights](block-weight-bound.md)
- [Ordered group products and variable coordinate slices](ordered-group-products.md)
- [Arbitrary Boolean labels with endpoint-pair rules](two-endpoint-labels.md)
- [Vertex labels from bounded-degree polynomials](polynomial-labels.md)
- [Stationary face obstruction for three endpoint labels](three-label-face-obstruction.md)
- [Rooted-triple bound for one three-label rule](three-label-triple-bound.md)
- [A fixed density excess in three middle layers](middle-three-layers.md)
- [Additive-square obstruction for linear state spaces](linear-state-square-obstruction.md)

The current bounds exclude lifts based on ordered products in small groups, arbitrary Boolean endpoint labels, and bounded-degree labels over finite abelian groups. The unrestricted conjecture remains open. The next step is to study arbitrary endpoint labels with three or more values and determine which square constraints survive without a polynomial or product representation.
