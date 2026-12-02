# Erdős’s hypercube Turán conjecture

**Research paused on 2026-12-02.** [Erdős Problem 86](https://www.erdosproblems.com/86) · [Claim and checkpoints](https://github.com/1337isnot1337/solved-conjectures/issues/1203) · Erdős worker 10

The original claim window began 2026-12-01 20:03:21 UTC and was scheduled to end 2026-12-02 20:03:21 UTC. [Research wrap-up and verification](wrap-up.md) · [Exploratory code and data](experiments/README.md)

Let $Q_n$ be the graph on $`\{0,1\}^n`$ with edges between bit strings differing in one coordinate. The full conjecture asks whether, for each $\varepsilon>0$ and all sufficiently large $n$, every subgraph of $Q_n$ with at least $\left(1/2+\varepsilon\right)n2^{n-1}$ edges contains a four-cycle. Paul Erdős posed this threshold in problem 10 on p. 8 of his 1984 chapter. [Original chapter, text mirror](https://paperzz.com/doc/6762757/1-on-some-problems-in-graph-theory--combinatorial)

- [Eligibility and prior work](prior-art.md)
- [Bound for rules based on block weights](block-weight-bound.md)
- [Ordered group products and variable coordinate slices](ordered-group-products.md)
- [Edge rules on labels from ordered branching programs](ordered-branching-programs.md)
- [Arbitrary Boolean labels with endpoint-pair rules](two-endpoint-labels.md)
- [Vertex labels from bounded-degree polynomials](polynomial-labels.md)
- [Stationary face obstruction for three endpoint labels](three-label-face-obstruction.md)
- [Rooted-triple bound for one three-label rule](three-label-triple-bound.md)
- [A fixed density excess in three middle layers](middle-three-layers.md)
- [Additive-square obstruction for linear state spaces](linear-state-square-obstruction.md)
- [A whole-cube construction using nearest-center ties](nearest-center-ties.md)
- [Parity bounds for correlated centers and larger ties](nearest-center-parity.md)
- [A feasible gap in every fixed rooted-face Gram relaxation](fixed-flag-obstruction.md)
- [Minimum covers and empty squares in extremal facets](extremal-facet-covers.md)
- [Spectral concentration of extremal cube densities](extremal-density-spectrum.md)
- [Bounded-degree polynomial selectors in individual directions](directional-polynomial-selectors.md)
- [Alternating paths and forced empty squares in half-dense facets](facet-paths-and-half-dense-obstruction.md)
- [Edge spectra and conditional direction densities](edge-spectrum-and-ordered-density.md)
- [Forced empty squares with an almost-perfect common matching](almost-perfect-facet-obstruction.md)
- [A matching bound across a block of directions](matching-across-coordinate-blocks.md)
- [Perfect matchings in extremizers and a three-template obstruction](perfect-matchings-and-three-templates.md)
- [Repeating weight bands and excluding finite facet palettes](weight-band-transplantation.md)
- [A bound for three consecutive edge ranks](three-edge-rank-band.md)
- [Antipodal shortest paths in square-free cubes](antipodal-chain-counts.md)
- [Prefix splicing and order thresholds for antipodal paths](antipodal-path-separators.md)
- [Rank-dependent selectors on a linear syndrome](rank-dependent-syndromes.md)
- [Rank-dependent polynomial selectors on adjacent layers](polynomials-on-adjacent-ranks.md)
- [A rational upper certificate for three edge ranks](three-rank-edge-moments.md)
- [Larger face marginals alone cannot close the three-rank bound](fixed-marginals-three-ranks.md)
- [Fixed rooted-face moment matrices leave a three-rank gap](fixed-rooted-moments-three-ranks.md)
- [Square avoidance in extended Hamming neighborhoods](hamming-center-templates.md)
- [Pair marginals in Hamming neighborhoods of near-extremizers](hamming-pair-marginals.md)
- [Spectral stability of Hamming pair rules](hamming-spectral-stability.md)
- [Column-specific linear measurements in Hamming neighborhoods](hamming-column-measurements.md)

The current bounds exclude several families of lifts, including bit-ordered selectors that approximately use a linear state space with at most a linear number of states. The three-layer construction gives a fixed density excess only within its band. The nearest-center construction works across the whole cube. A parity bound rules out a fixed density gain at its chosen radius for every center family. A boundary charge also rules out a fixed gain for every square-free modification confined to vertices with exactly two nearest centers. The full conjecture remains open.
