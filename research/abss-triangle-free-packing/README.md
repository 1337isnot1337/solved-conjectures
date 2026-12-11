# Allen–Böttcher–Skokan–Sudakov’s triangle-free packing question

**Yes, for all sufficiently large degrees in the range of the question.** A host graph on $n$ vertices with minimum degree at least

```math
\left(1-10^{-13}\frac{\log d}{d}\right)n
```

contains every triangle-free graph on $n$ vertices of maximum degree at most $d$, for all sufficiently large integers $d$ and all $n\ge 2d^5$.

Allen, Böttcher, Skokan and Sudakov proved a logarithmic improvement over the classical packing threshold for bipartite graphs. In [Section 7 of their paper](https://arxiv.org/pdf/2607.17808v2#page=16) they asked whether this gain survives for all triangle-free graphs, including graphs of unbounded chromatic number. Their bipartite lower examples show the order of the gain here is best possible. The optimal constant is unknown.

## How the proof works

Assign vertices in small random batches. Even a rejected assignment tells us which images to exclude. By keeping those exclusions, we make the updates for two adjacent vertices depend on disjoint sets of random choices. We can then bound how much the remaining choices overlap the forbidden pairs of images. A weighted matching argument maintains enough choices to use every vertex in the host exactly once.

[Main argument](PROOF.md) · [Simultaneous estimates](CONCENTRATION.md) · [Matching and completion](COMPLETION.md) · [Self-audit and checks](AUDIT.md) · [Source and prior work](SOURCES.md)

**Verification.** Written argument and author self-audit with [finite checks](check.py). No independent review, journal refereeing or Lean verification is claimed. The [research record](https://github.com/1337isnot1337/solved-conjectures/issues/1455) tracks this result. The separate [spanning hypercube problem](https://www.erdosproblems.com/1035) asks for a constant missing fraction and remains open.

## Credit and citation

Cinna Davis directed the research. OpenAI Codex developed the proof and checks. Peter Allen, Julia Böttcher, Jozef Skokan and Benny Sudakov posed the question and proved the bipartite case.

If you use this result, please credit its authors and cite [Cinna Davis](https://itsdavis.com/), [this proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/PROOF.md) and [the source question](https://arxiv.org/abs/2607.17808v2). For a particular calculation, link to [the exact check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/check.py). When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
